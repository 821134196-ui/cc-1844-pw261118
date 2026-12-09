#!/usr/bin/env bash
# ===========================================================================
# Reproducible build for the certified two-system lineage delivery.
#
# This mirrors the Makefile but needs only Coq 8.16.x and OCaml 4.13.x on
# PATH (the delivery container does not ship GNU make).  Every Coq file is
# compiled in dependency order; compiling coq/Extract.v runs the extraction
# that writes build/lineage_core.{ml,mli}; then the extracted verified
# core is linked with the compact native driver (src/driver.ml).
#
# Usage:
#   tools/build.sh            build bin/lineage
#   tools/build.sh test       build, then run tools/test_all.py (89 checks)
#   tools/build.sh selftest   build, then run bin/lineage selftest
#   tools/build.sh audit     build, then run the Print Assumptions audit
#   tools/build.sh clean      remove all generated artifacts
#
# Environment overrides: COQC, OCAMLOPT, PYTHON.
# ASCII-only sources and output.
# ===========================================================================
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"
cd "$ROOT"

COQC="${COQC:-coqc}"
OCAMLOPT="${OCAMLOPT:-ocamlopt}"
PYTHON="${PYTHON:-python3}"
COQFLAGS="-q -R coq Lineage"

# Dependency order: each file Require-imports the earlier ones.
COQ_ORDER="Util Model Maps Parse Check Produce Emit RefDecide Main Demo Extract"

clean() {
  rm -rf build bin certs
  rm -f coq/*.vo coq/*.vok coq/*.vos coq/*.glob coq/*.aux coq/.*.aux
  rm -f coq/ChkTmp.* coq/HelloTest.*
  rm -f src/*.cmi src/*.cmx src/*.cmo src/*.o src/*.cmt src/*.cmti
  find tools -type d -name __pycache__ -prune -exec rm -rf {} + 2>/dev/null || true
  echo "CLEAN ok"
}

build() {
  mkdir -p build bin
  for f in $COQ_ORDER; do
    echo "COQ  coq/$f.v"
    "$COQC" $COQFLAGS "coq/$f.v"
  done
  test -f build/lineage_core.ml
  test -f build/lineage_core.mli
  echo "OCAML compile interface"
  "$OCAMLOPT" -c -I build build/lineage_core.mli
  echo "OCAML link bin/lineage"
  "$OCAMLOPT" -O2 -o bin/lineage -I build build/lineage_core.ml src/driver.ml
  echo "BUILD ok: bin/lineage"
}

audit() {
  mkdir -p build
  "$COQC" -R coq Lineage coq/Demo.v > build/demo_audit.txt 2>&1
  local n
  n="$(grep -c "Closed under the global context" build/demo_audit.txt || true)"
  if [ "$n" -eq 3 ]; then
    echo "AUDIT OK: verify_cert_sound, check_cycle_has_cycle," \
         "check_acyclic_cert_sound are all Closed under the global context"
  else
    echo "AUDIT FAILED: expected 3 'Closed under the global context', got $n" >&2
    cat build/demo_audit.txt >&2
    exit 1
  fi
}

case "${1:-build}" in
  build)
    build
    ;;
  test)
    build
    exec "$PYTHON" -I -u tools/test_all.py
    ;;
  selftest)
    build
    exec ./bin/lineage selftest
    ;;
  audit)
    build
    audit
    ;;
  clean)
    clean
    ;;
  *)
    echo "usage: $0 [build|test|selftest|audit|clean]" >&2
    exit 64
    ;;
esac
