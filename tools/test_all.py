#!/usr/bin/env python3
"""End-to-end acceptance suite for the certified lineage merge delivery.

Run with the isolated Python interpreter (the same way the independent oracle
is required to run)::

    python3 -I tools/test_all.py

What it checks:

  1. The delivered OCaml binary (linked from the extracted Coq checker and
     producer) passes its built-in three-shape selftest.
  2. Each shipped example (alias self-loop, cross-table mixed ring, acyclic
     cross-system chain) is decided correctly; the emitted certificate is
     accepted by BOTH the Coq-extracted checker (`bin/lineage verify`) and the
     independent stdlib Python oracle (`tools/lineage_ref.py verify`).
  3. The in-Coq naive reference (`bin/lineage refdecide`) agrees on the
     small examples, and the Python oracle's independent decision agrees.
  4. The cycle witnesses carry ordered edge ids and preserve every provenance
     tag: the cross-table ring contains L@A, X@A, L@B and X@B; the self
     loop is the length-1 X@A self-loop.
  5. Tampered / malformed certificates and graphs are rejected (exit 2 for a
     well-formed but false certificate, exit 1 for parse/IO errors) by the
     binary and by the Python oracle.
  6. The two generated 100,000-edge fixtures are decided and verified; the
     cross ring keeps all 100k steps with counts LA=49999 XA=1 LB=49999
     XB=1; the DAG yields 100001 ranks and origin witnesses.  Peak RSS of the
     binary is measured with fork + wait4 (ru_maxrss, KB on Linux) and must
     be <= 131072 KB (128 MiB) for both decide and verify.

The suite writes all generated artefacts under build/testwork/.  It exits 0
iff every check passes.
"""

from __future__ import annotations

import os
import re
import subprocess
import sys
import time
from pathlib import Path
from typing import Dict, List, Optional, Tuple

ROOT = Path(__file__).resolve().parent.parent
BIN = ROOT / "bin" / "lineage"
ORACLE = ROOT / "tools" / "lineage_ref.py"
GEN = ROOT / "tools" / "gen_fixtures.py"
WORK = ROOT / "build" / "testwork"
FIX = WORK / "fixtures"
CERTDIR = WORK / "certs"

MEM_LIMIT_KB = 131072  # 128 MiB as measured by rusage ru_maxrss on Linux
BENCH_TIMEOUT_S = 180

passed = 0
failed = 0
failures: List[str] = []
measurements: List[Dict[str, object]] = []


def check(name: str, cond: bool, detail: str = "") -> None:
    global passed, failed
    if cond:
        passed += 1
        print(f"  PASS  {name}")
    else:
        failed += 1
        failures.append(f"{name} :: {detail}")
        print(f"  FAIL  {name} -- {detail}")


def py_cmd(*args: str) -> List[str]:
    return [sys.executable, "-I", str(ORACLE), *args]


def run(cmd: List[str], timeout: int = 120) -> subprocess.CompletedProcess:
    return subprocess.run(cmd, cwd=str(ROOT), capture_output=True,
                         text=True, timeout=timeout)


def run_measured(cmd: List[str], out_path: Path, err_path: Path
                 ) -> Tuple[int, int, float]:
    """Fork/exec [cmd] with stdout/stderr to files; return (rc, rss_kb, wall_s).

    Uses os.wait4 so the child's rusage.ru_maxrss (peak resident set in KB on
    Linux) is captured exactly like an external grading harness would.
    """
    out_fd = os.open(str(out_path), os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o644)
    err_fd = os.open(str(err_path), os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o644)
    t0 = time.monotonic()
    pid = os.fork()
    if pid == 0:
        try:
            os.dup2(out_fd, 1)
            os.dup2(err_fd, 2)
            if out_fd > 2:
                os.close(out_fd)
            if err_fd > 2 and err_fd != out_fd:
                os.close(err_fd)
            os.execv(cmd[0], cmd)
        except BaseException as exc:  # pragma: no cover - child failure path
            os.write(2, f"exec failed: {exc}\n".encode())
        os._exit(127)
    os.close(out_fd)
    os.close(err_fd)
    _, status, rusage = os.wait4(pid, 0)
    wall = time.monotonic() - t0
    rc = os.waitstatus_to_exitcode(status)
    return rc, int(rusage.ru_maxrss), wall


def read(path: Path) -> str:
    return path.read_text(encoding="ascii", errors="replace")


def section(title: str) -> None:
    print(f"\n=== {title} ===")


# ---------------------------------------------------------------------------
# Test groups
# ---------------------------------------------------------------------------

def test_selftest() -> None:
    section("1. built-in Coq round-trip selftest")
    if not BIN.exists():
        check("binary exists", False, f"{BIN} missing -- run 'make' first")
        return
    p = run([str(BIN), "selftest"], timeout=120)
    check("selftest exit 0", p.returncode == 0,
          f"rc={p.returncode} stderr={p.stderr[:300]} stdout={p.stdout[:500]}")
    for line in ("SELFTEST self_loop OK CYCLE steps=1",
                 "SELFTEST cross_table OK CYCLE steps=4",
                 "SELFTEST acyclic_ok OK TOPO nodes=7 origins=7",
                 "SELFTEST DONE"):
        check(f"selftest marker: {line}", line in p.stdout, p.stdout[:800])


EXPECT = {
    "self_loop": {"rc": 2, "result": "RESULT CYCLE",
                  "oracle_class": "PYREF DECISION CYCLE length=1",
                  "ref_marker": "REF RESULT CYCLE"},
    "cross_table": {"rc": 2, "result": "RESULT CYCLE",
                    "oracle_class": "PYREF DECISION CYCLE length=4",
                    "ref_marker": "REF RESULT CYCLE"},
    "acyclic_ok": {"rc": 0, "result": "RESULT TOPO",
                   "oracle_class": "PYREF DECISION TOPO nodes=7",
                   "ref_marker": "REF RESULT TOPO"},
}


def test_examples() -> Dict[str, Path]:
    section("2. shipped examples: decide / Coq verify / Python oracle / ref")
    certs: Dict[str, Path] = {}
    for name, exp in EXPECT.items():
        graph = ROOT / "examples" / f"{name}.lyn"
        cert = CERTDIR / f"{name}.lyncert"
        certs[name] = cert
        check(f"[{name}] graph file exists", graph.exists(), str(graph))

        d = run([str(BIN), "decide", str(graph), "--cert-out", str(cert)],
                timeout=120)
        check(f"[{name}] decide exit {exp['rc']}", d.returncode == exp["rc"],
              f"rc={d.returncode} stderr={d.stderr[:400]} out={d.stdout[:400]}")
        check(f"[{name}] report marker {exp['result']}",
              exp["result"] in d.stdout, d.stdout[:600])
        check(f"[{name}] certificate file written", cert.exists() and cert.stat().st_size > 0,
              str(cert))

        v = run([str(BIN), "verify", str(graph), str(cert)], timeout=120)
        check(f"[{name}] Coq checker accepts emitted cert (exit 0)",
              v.returncode == 0 and "RESULT ACCEPT" in v.stdout,
              f"rc={v.returncode} out={v.stdout[:300]} err={v.stderr[:200]}")

        ov = run(py_cmd("verify", str(graph), str(cert)), timeout=120)
        check(f"[{name}] Python oracle accepts emitted cert",
              ov.returncode == 0 and "PYREF VERIFY ACCEPT" in ov.stdout,
              f"rc={ov.returncode} out={ov.stdout[:400]} err={ov.stderr[:200]}")

        od = run(py_cmd("decide", str(graph)), timeout=120)
        check(f"[{name}] Python oracle decision agrees ({exp['oracle_class']})",
              od.returncode == 0 and exp["oracle_class"] in od.stdout,
              f"rc={od.returncode} out={od.stdout[:500]}")

        rd = run([str(BIN), "refdecide", str(graph)], timeout=120)
        check(f"[{name}] in-Coq naive reference agrees ({exp['ref_marker']})",
              rd.returncode == 0 and exp["ref_marker"] in rd.stdout,
              f"rc={rd.returncode} out={rd.stdout[:500]} err={rd.stderr[:200]}")

        if name == "self_loop":
            check("[self_loop] report shows length 1",
                  "CYCLE_LENGTH 1" in d.stdout, d.stdout[:400])
            check("[self_loop] witness is X@A self-loop 7 -> 7",
                  "WALK 0 EID 0 X@A 7 -> 7" in d.stdout, d.stdout[:800])
            check("[self_loop] oracle counts XA=1 only",
                  "PYREF VERIFY ACCEPT CYCLE steps=1 LA=0 XA=1 LB=0 XB=0" in ov.stdout,
                  ov.stdout)
            check("[self_loop] oracle own step line is '0'",
                  "PYREF CYCLE_STEPS 0\n" in od.stdout, od.stdout)
        if name == "cross_table":
            check("[cross_table] report length 4",
                  "CYCLE_LENGTH 4" in d.stdout, d.stdout[:400])
            for tag in ("L@A", "X@A", "L@B", "X@B"):
                check(f"[cross_table] walk preserves provenance tag {tag}",
                      tag in d.stdout, "full WALK section:\n" + d.stdout)
            check("[cross_table] counts line LA=1 XA=1 LB=1 XB=1",
                  "PROVENANCE_COUNTS LA=1 XA=1 LB=1 XB=1" in d.stdout, d.stdout)
            check("[cross_table] Python oracle cert counts all four tags",
                  "PYREF VERIFY ACCEPT CYCLE steps=4 LA=1 XA=1 LB=1 XB=1" in ov.stdout,
                  ov.stdout)
            check("[cross_table] Python oracle extracts canonical [0 1 2 3]",
                  "PYREF CYCLE_STEPS 0 1 2 3\n" in od.stdout, od.stdout)
            check("[cross_table] Coq reference extracts [0 1 2 3]",
                  "REF RESULT CYCLE 0 1 2 3 " in rd.stdout, rd.stdout)
        if name == "acyclic_ok":
            check("[acyclic_ok] report counters",
                  "TOPO_NODES 7" in d.stdout and "ORIGIN_WITNESSES 7" in d.stdout
                  and "SYS_A_NODES 3" in d.stdout and "SYS_B_NODES 3" in d.stdout,
                  d.stdout[:600])
            check("[acyclic_ok] Python oracle sees 7 nodes / 7 origins",
                  "PYREF VERIFY ACCEPT TOPO nodes=7 origins=7" in ov.stdout, ov.stdout)
    return certs


def write_tamper(name: str, text: str) -> Path:
    p = CERTDIR / name
    p.write_text(text, encoding="ascii")
    return p


def test_tamper(certs: Dict[str, Path]) -> None:
    section("3. tamper / invalid certificates and graphs must be rejected")
    cross = read(certs["cross_table"])
    ok_topo = read(certs["acyclic_ok"])

    # 3a. cycle step references a missing edge id.
    t = re.sub(r"^CYCLE .*$", "CYCLE 3 0 1 9", cross, count=1, flags=re.M)
    p = write_tamper("tamper_cycle_missing_eid.lyncert", t)
    v = run([str(BIN), "verify", str(ROOT / "examples/cross_table.lyn"), str(p)])
    check("tampered cycle (missing eid) -> binary exit 2 REJECT",
          v.returncode == 2 and "RESULT REJECT" in v.stdout,
          f"rc={v.returncode} out={v.stdout[:200]}")
    ov = run(py_cmd("verify", str(ROOT / "examples/cross_table.lyn"), str(p)))
    check("tampered cycle (missing eid) -> oracle rejects",
          ov.returncode == 2 and "PYREF VERIFY REJECT" in ov.stdout, ov.stdout)

    # 3b. adjacency broken by swapping in a wrong repeated id.
    p = write_tamper("tamper_cycle_adj.lyncert",
                     cross.replace("CYCLE 3 0 1 2", "CYCLE 3 0 1 0"))
    v = run([str(BIN), "verify", str(ROOT / "examples/cross_table.lyn"), str(p)])
    check("tampered cycle (broken adjacency) -> binary exit 2 REJECT",
          v.returncode == 2 and "RESULT REJECT" in v.stdout,
          f"rc={v.returncode} out={v.stdout[:200]}")
    ov = run(py_cmd("verify", str(ROOT / "examples/cross_table.lyn"), str(p)))
    check("tampered cycle (broken adjacency) -> oracle rejects",
          ov.returncode == 2 and "PYREF VERIFY REJECT" in ov.stdout, ov.stdout)

    # 3c. TOPO rank violation (swap adjacent ranks).
    p = write_tamper("tamper_topo_rank.lyncert",
                     ok_topo.replace("TOPO 0 1 2 3 4 5 6",
                                     "TOPO 0 2 1 3 4 5 6"))
    v = run([str(BIN), "verify", str(ROOT / "examples/acyclic_ok.lyn"), str(p)])
    check("tampered TOPO (rank order) -> binary exit 2 REJECT",
          v.returncode == 2 and "RESULT REJECT" in v.stdout,
          f"rc={v.returncode} out={v.stdout[:200]}")
    ov = run(py_cmd("verify", str(ROOT / "examples/acyclic_ok.lyn"), str(p)))
    check("tampered TOPO (rank order) -> oracle rejects",
          ov.returncode == 2 and "PYREF VERIFY REJECT" in ov.stdout, ov.stdout)

    # 3d. origin provenance tag flipped (L -> X on an L edge).
    p = write_tamper("tamper_origin_tag.lyncert",
                     ok_topo.replace("ORIGIN 0 A L 0", "ORIGIN 0 A X 0", 1))
    v = run([str(BIN), "verify", str(ROOT / "examples/acyclic_ok.lyn"), str(p)])
    check("tampered origin tag -> binary exit 2 REJECT",
          v.returncode == 2 and "RESULT REJECT" in v.stdout,
          f"rc={v.returncode} out={v.stdout[:300]}")
    ov = run(py_cmd("verify", str(ROOT / "examples/acyclic_ok.lyn"), str(p)))
    check("tampered origin tag -> oracle rejects",
          ov.returncode == 2 and "PYREF VERIFY REJECT" in ov.stdout, ov.stdout)

    # 3e. certificate with wrong claim against a different graph.
    v = run([str(BIN), "verify", str(ROOT / "examples/acyclic_ok.lyn"),
             str(certs["cross_table"])])
    check("cross cert checked against DAG graph -> binary exit 2",
          v.returncode == 2 and "RESULT REJECT" in v.stdout,
          f"rc={v.returncode} out={v.stdout[:200]}")

    # 3f. garbage certificate -> parse error exit 1.
    p = write_tamper("garbage.lyncert", "this is not a lineage certificate\n")
    v = run([str(BIN), "verify", str(ROOT / "examples/self_loop.lyn"), str(p)])
    check("garbage cert -> binary exit 1 parse error",
          v.returncode == 1 and "LYN CERTIFICATE PARSE ERROR" in v.stdout,
          f"rc={v.returncode} out={v.stdout[:300]} err={v.stderr[:200]}")
    ov = run(py_cmd("verify", str(ROOT / "examples/self_loop.lyn"), str(p)))
    check("garbage cert -> oracle exit 1 parse error",
          ov.returncode == 1 and "PYREF PARSE ERROR" in ov.stdout, ov.stdout)

    # 3g. cycle cert missing END -> parse error exit 1.
    p = write_tamper("no_end.lyncert", "LYNCERT/1\nKIND CYCLE\nCYCLE 0\n")
    v = run([str(BIN), "verify", str(ROOT / "examples/self_loop.lyn"), str(p)])
    check("cert without END -> binary exit 1", v.returncode == 1,
          f"rc={v.returncode} out={v.stdout[:300]}")
    ov = run(py_cmd("verify", str(ROOT / "examples/self_loop.lyn"), str(p)))
    check("cert without END -> oracle exit 1", ov.returncode == 1,
          f"rc={ov.returncode} out={ov.stdout[:300]}")

    # 3h. malformed graph files -> decide exit 1.
    bad1 = WORK / "bad_arity.lyn"
    bad1.write_text("@lineage-merge/1\nL A 0\n", encoding="ascii")
    d = run([str(BIN), "decide", str(bad1)])
    check("malformed graph (3 fields) -> decide exit 1 with LINE",
          d.returncode == 1 and "LYN PARSE ERROR" in d.stdout and "LINE 2" in d.stdout,
          f"rc={d.returncode} out={d.stdout[:300]}")
    od = run(py_cmd("decide", str(bad1)))
    check("malformed graph -> oracle exit 1",
          od.returncode == 1 and "PYREF PARSE ERROR" in od.stdout, od.stdout)

    bad2 = WORK / "bad_tag.lyn"
    bad2.write_text("@lineage-merge/1\nZ A 0 1\n", encoding="ascii")
    d = run([str(BIN), "decide", str(bad2)])
    check("bad edge tag -> decide exit 1", d.returncode == 1
          and "edge tag must be L" in d.stdout, d.stdout[:300])

    # 3i. missing input file -> driver error exit 1.
    d = run([str(BIN), "decide", str(WORK / "does_not_exist.lyn")])
    check("missing graph file -> driver exit 1", d.returncode == 1
          and "LYN DRIVER ERROR" in d.stderr,
          f"rc={d.returncode} err={d.stderr[:200]}")


def count_edge_lines(path: Path) -> int:
    n = 0
    for raw in read(path).splitlines():
        t = raw.split()
        if len(t) == 4 and t[0] in ("L", "X") and t[1] in ("A", "B"):
            n += 1
    return n


def test_scale() -> None:
    section("4. 100,000-edge scale: decisions, verification, RSS <= 128 MiB")
    if not BIN.exists():
        check("binary exists for benchmark", False, str(BIN))
        return
    g = subprocess.run([sys.executable, "-I", str(GEN), str(FIX)],
                       capture_output=True, text=True, timeout=120)
    check("generator runs under python3 -I", g.returncode == 0,
          f"rc={g.returncode} {g.stdout} {g.stderr}")
    print("    " + g.stdout.strip().replace("\n", "\n    "))

    cross_g = FIX / "big_cross_100k.lyn"
    dag_g = FIX / "big_dag_100k.lyn"
    check("big_cross has exactly 100000 edge lines",
          count_edge_lines(cross_g) == 100000, str(cross_g))
    check("big_dag has exactly 100000 edge lines",
          count_edge_lines(dag_g) == 100000, str(dag_g))

    cases = [
        ("big_cross_100k", cross_g, 2, "cycle",
         ["RESULT CYCLE", "CYCLE_LENGTH 100000",
          "PROVENANCE_COUNTS LA=49999 XA=1 LB=49999 XB=1"]),
        ("big_dag_100k", dag_g, 0, "topo",
         ["RESULT TOPO", "TOPO_NODES 100001", "SYS_A_NODES 50001",
          "SYS_B_NODES 50000", "ORIGIN_WITNESSES 100001"]),
    ]
    for name, graph, want_rc, kind, markers in cases:
        cert = CERTDIR / f"{name}.lyncert"
        out_f = WORK / f"{name}.decide.out"
        err_f = WORK / f"{name}.decide.err"
        rc, rss_kb, wall = run_measured(
            [str(BIN), "decide", str(graph), "--cert-out", str(cert)],
            out_f, err_f)
        out = read(out_f) if out_f.exists() else ""
        err = read(err_f) if err_f.exists() else ""
        measurements.append({"case": f"decide:{name}", "rss_kb": rss_kb,
                             "wall_s": round(wall, 3)})
        print(f"    decide {name}: rc={rc} rss={rss_kb/1024:.1f} MiB "
              f"wall={wall:.2f}s")
        check(f"[{name}] decide exit {want_rc}", rc == want_rc,
              f"rc={rc} err={err[:300]} out={out[:300]}")
        for m in markers:
            check(f"[{name}] report contains '{m}'", m in out,
                  f"missing marker; out head: {out[:400]}")
        check(f"[{name}] RSS {rss_kb} KB <= {MEM_LIMIT_KB} KB (128 MiB)",
              rss_kb <= MEM_LIMIT_KB, f"ru_maxrss={rss_kb} KB")
        check(f"[{name}] decide runtime < {BENCH_TIMEOUT_S}s",
              wall < BENCH_TIMEOUT_S, f"wall={wall:.1f}s")
        check(f"[{name}] cert produced and non-empty",
              cert.exists() and cert.stat().st_size > 1000,
              f"size={cert.stat().st_size if cert.exists() else 0}")

        vout_f = WORK / f"{name}.verify.out"
        verr_f = WORK / f"{name}.verify.err"
        vrc, vrss, vwall = run_measured(
            [str(BIN), "verify", str(graph), str(cert)], vout_f, verr_f)
        vout = read(vout_f) if vout_f.exists() else ""
        verr = read(verr_f) if verr_f.exists() else ""
        measurements.append({"case": f"verify:{name}", "rss_kb": vrss,
                             "wall_s": round(vwall, 3)})
        print(f"    verify {name}: rc={vrc} rss={vrss/1024:.1f} MiB "
              f"wall={vwall:.2f}s")
        expect_kind_line = ("KIND CYCLE STEPS 100000" if kind == "cycle"
                           else "KIND TOPO NODES 100001")
        check(f"[{name}] Coq checker verifies 100k cert (exit 0 ACCEPT)",
              vrc == 0 and "RESULT ACCEPT" in vout and expect_kind_line in vout,
              f"rc={vrc} out={vout[:300]} err={verr[:200]}")
        check(f"[{name}] verify RSS {vrss} KB <= {MEM_LIMIT_KB} KB",
              vrss <= MEM_LIMIT_KB, f"ru_maxrss={vrss} KB")

        ov = run(py_cmd("verify", str(graph), str(cert)), timeout=BENCH_TIMEOUT_S)
        if kind == "cycle":
            want = ("PYREF VERIFY ACCEPT CYCLE steps=100000 "
                    "LA=49999 XA=1 LB=49999 XB=1")
        else:
            want = "PYREF VERIFY ACCEPT TOPO nodes=100001 origins=100001"
        check(f"[{name}] independent Python oracle verifies 100k cert",
              ov.returncode == 0 and want in ov.stdout,
              f"rc={ov.returncode} out={ov.stdout[:400]} err={ov.stderr[:200]}")

        od = run(py_cmd("decide", str(graph)), timeout=BENCH_TIMEOUT_S)
        if kind == "cycle":
            want_dec = "PYREF DECISION CYCLE length=100000"
            want_counts = "PYREF CYCLE_COUNTS LA=49999 XA=1 LB=49999 XB=1"
        else:
            want_dec = "PYREF DECISION TOPO nodes=100001"
            want_counts = None
        check(f"[{name}] Python oracle independent scale decision",
              od.returncode == 0 and want_dec in od.stdout and
              (want_counts is None or want_counts in od.stdout),
              f"rc={od.returncode} out={od.stdout[:500]} err={od.stderr[:200]}")


def test_oracle_self_consistency() -> None:
    section("5. oracle sanity: its own cycle witness verifies")
    # The oracle's decide on cross_table emits [0 1 2 3]; write that witness
    # as a cert and have the oracle verify it (cross-implementation contract
    # check of the oracle itself).
    cert = WORK / "oracle_cross.lyncert"
    cert.write_text("LYNCERT/1\nKIND CYCLE\nCYCLE 0 1 2 3\nEND\n",
                    encoding="ascii")
    ov = run(py_cmd("verify", str(ROOT / "examples/cross_table.lyn"), str(cert)))
    check("oracle verifies canonical [0 1 2 3] cross witness",
          ov.returncode == 0 and "ACCEPT" in ov.stdout, ov.stdout)


def main() -> int:
    WORK.mkdir(parents=True, exist_ok=True)
    FIX.mkdir(parents=True, exist_ok=True)
    CERTDIR.mkdir(parents=True, exist_ok=True)
    print(f"lineage acceptance suite  root={ROOT}")
    print(f"python={sys.executable}  isolated oracle via -I")
    t_start = time.monotonic()
    test_selftest()
    certs = test_examples()
    test_tamper(certs)
    test_oracle_self_consistency()
    test_scale()

    section("MEASUREMENTS (binary, fork+wait4 ru_maxrss)")
    for m in measurements:
        print(f"  {m['case']:<28} RSS={m['rss_kb']/1024:7.2f} MiB "
              f"({m['rss_kb']} KB)  wall={m['wall_s']:.2f}s")
    worst = max((int(m["rss_kb"]) for m in measurements), default=0)
    print(f"  worst RSS = {worst} KB = {worst/1024:.2f} MiB "
          f"(limit {MEM_LIMIT_KB} KB = 128 MiB)")
    print(f"\nTOTAL: {passed} passed, {failed} failed, "
          f"suite wall {time.monotonic()-t_start:.1f}s")
    summary = WORK / "summary.txt"
    lines = [f"passed={passed} failed={failed}",
             f"worst_rss_kb={worst} limit_kb={MEM_LIMIT_KB}"]
    lines += [f"{m['case']} rss_kb={m['rss_kb']} wall_s={m['wall_s']}"
              for m in measurements]
    summary.write_text("\n".join(lines) + "\n", encoding="ascii")
    if failures:
        print("\nFAILURES:")
        for f in failures:
            print(f"  - {f}")
        return 1
    print("\nALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
