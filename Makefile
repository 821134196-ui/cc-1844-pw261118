# ===========================================================================
# Lineage: certified two-system sample-lineage merge decision.
#
# Toolchain (versions used for the delivered binary):
#   Coq 8.16.1   (/usr/bin/coqc, COQLIB=/usr/lib/ocaml/coq/)
#   OCaml 4.13.1 (/usr/bin/ocamlopt)
#   Python 3.11  (oracle/generator; the suite invokes it with `python3 -I`)
#
# Common targets:
#   make            build bin/lineage from the Coq sources + extraction
#   make test       run the full 89-check acceptance suite (tools/test_all.py)
#   make selftest   run the binary's built-in three-shape Coq round-trip
#   make audit      recompile coq/Demo.v and assert the 3 soundness theorems
#                   are "Closed under the global context" (no axioms/Admitted)
#   make fixtures   regenerate the 100k-edge fixtures under build/fixtures
#   make clean      remove all generated artifacts
# ===========================================================================

COQC      ?= coqc
OCAMLOPT  ?= ocamlopt
PYTHON    ?= python3
COQFLAGS  := -q -R coq Lineage

# Compilation order matters: each file Require-imports the earlier ones.
# Extract.v is last: compiling it runs the extraction that writes
# build/lineage_core.ml and build/lineage_core.mli.
COQ_ORDER := Util Model Maps Parse Check Produce Emit RefDecide Main Demo Extract

COQ_STAMP := build/.coq-stamp
CORE_ML   := build/lineage_core.ml
CORE_MLI  := build/lineage_core.mli
BIN       := bin/lineage

.PHONY: all test selftest audit fixtures clean help

all: $(BIN)

# --- Coq chain + extraction (stamped; reruns only when a .v changes) ------
$(COQ_STAMP): $(wildcard coq/*.v)
	mkdir -p build bin
	@for f in $(COQ_ORDER); do \
	  echo "COQ  coq/$$f.v"; \
	  $(COQC) $(COQFLAGS) coq/$$f.v || { echo "coqc failed on coq/$$f.v"; exit 1; }; \
	done
	@test -f $(CORE_ML) && test -f $(CORE_MLI) || { echo "extraction did not produce $(CORE_ML)"; exit 1; }
	touch $@

# --- OCaml link: extracted verified core + compact native I/O driver -------
$(BIN): $(COQ_STAMP) $(CORE_MLI) src/driver.ml
	$(OCAMLOPT) -c -I build $(CORE_MLI)
	$(OCAMLOPT) -O2 -o $@ -I build $(CORE_ML) src/driver.ml
	@echo "LINK $@"

# --- Acceptance suite (regenerates its own fixtures under build/testwork) -
test: $(BIN)
	$(PYTHON) -I -u tools/test_all.py

selftest: $(BIN)
	./$(BIN) selftest

# --- Trusted-core assumption audit -----------------------------------------
audit: $(COQ_STAMP)
	mkdir -p build
	$(COQC) -R coq Lineage coq/Demo.v > build/demo_audit.txt 2>&1
	@n=$$(grep -c "Closed under the global context" build/demo_audit.txt); \
	if [ "$$n" -eq 3 ]; then \
	  echo "AUDIT OK: verify_cert_sound / check_cycle_has_cycle /" \
	       "check_acyclic_cert_sound are all Closed under the global context"; \
	else \
	  echo "AUDIT FAILED: expected 3 'Closed under the global context', got $$n"; \
	  cat build/demo_audit.txt; exit 1; \
	fi

# --- Large fixtures for manual profiling / measurements --------------------
fixtures: $(COQ_STAMP)
	mkdir -p build/fixtures
	$(PYTHON) -I tools/gen_fixtures.py build/fixtures

clean:
	rm -rf build bin certs
	rm -f coq/*.vo coq/*.vok coq/*.vos coq/*.glob coq/*.aux coq/.*.aux
	rm -f coq/ChkTmp.* coq/HelloTest.*
	rm -f src/*.cmi src/*.cmx src/*.cmo src/*.o src/*.cmt src/*.cmti
	find tools -type d -name __pycache__ -prune -exec rm -rf {} +

help:
	@echo "make            build $(BIN)"
	@echo "make test       run tools/test_all.py (89 checks, RSS gate)"
	@echo "make selftest   run the embedded Coq round-trip self-test"
	@echo "make audit      Print Assumptions audit of the three soundness theorems"
	@echo "make fixtures   generate 100k-edge fixtures in build/fixtures"
	@echo "make clean      remove generated files"
