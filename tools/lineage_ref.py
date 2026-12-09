#!/usr/bin/env python3
"""Independent reference oracle for the certified lineage-merge delivery.

This is a second, deliberately simple implementation of the SAME external
grammar and certificate contract as the Coq development in ../coq.  It is
stdlib-only and is meant to be run under isolated mode::

    python3 -I tools/lineage_ref.py decide   <graph.lyn>
    python3 -I tools/lineage_ref.py verify   <graph.lyn> <cert.lyncert>
    python3 -I tools/lineage_ref.py check     <graph.lyn> <cert.lyncert>

It is independent of the extracted OCaml binary: the parsing, Kahn
decision, cycle extraction and certificate checks here are written
directly against the grammar specification (see README.md).  The test
harness (tools/test_all.py) cross-checks the Coq/OCaml decision and the
Coq-verified checker against this oracle, and uses it to inspect the
provenance tags carried by a cycle witness.

Exit codes:
    0  decide: graph parsed and decided; verify: certificate ACCEPTED
    2  verify: certificate parsed but REJECTED by the semantic checks
    1  usage error or malformed input (parse error)
"""

from __future__ import annotations

import sys
from dataclasses import dataclass, field
from typing import Dict, List, Optional, Tuple

HEADER = "@lineage-merge/1"
CERT_HEADER = "LYNCERT/1"

SYS_A = "A"
SYS_B = "B"
KIND_LIN = "L"
KIND_ALIAS = "X"


class ParseError(Exception):
    def __init__(self, line: int, message: str):
        super().__init__(f"line {line}: {message}")
        self.line = line
        self.message = message


# ---------------------------------------------------------------------------
# Strict grammar helpers (mirror coq/Util.v parse_nat: digits only)
# ---------------------------------------------------------------------------

def parse_nat(token: str) -> Optional[int]:
    if not token:
        return None
    if not all("0" <= ch <= "9" for ch in token):
        return None
    return int(token)


def read_ascii(path: str) -> str:
    # The delivery format is ASCII by specification.  Decode strictly so a
    # non-ASCII byte is a parse failure rather than silently reinterpreting.
    with open(path, "rb") as fh:
        return fh.read().decode("ascii")


def physical_lines(text: str) -> List[str]:
    # str.split('\n') keeps a trailing empty element for a final newline,
    # matching the Coq collect_lines behaviour closely enough for line numbers.
    return text.split("\n")


# ---------------------------------------------------------------------------
# Graph model and parser (mirror coq/Parse.v parse_graph)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class Edge:
    eid: int
    src: int
    dst: int
    sys: str   # "A" | "B"
    kind: str  # "L" | "X"


@dataclass
class Graph:
    edges: List[Edge] = field(default_factory=list)

    def edge_by_id(self) -> Dict[int, Edge]:
        return {e.eid: e for e in self.edges}

    def endpoints(self) -> set:
        nodes = set()
        for e in self.edges:
            nodes.add(e.src)
            nodes.add(e.dst)
        return nodes

    def lin_edges(self, system: str) -> List[Edge]:
        return [e for e in self.edges if e.kind == KIND_LIN and e.sys == system]


def parse_graph_text(text: str) -> Graph:
    graph = Graph()
    next_eid = 0
    for lineno, raw in enumerate(physical_lines(text), start=1):
        toks = raw.split()  # whitespace runs (space/tab/CR/...)
        if not toks:
            continue
        first = toks[0]
        if first[0] == "#":
            continue
        if first == HEADER:
            continue
        if len(toks) != 4:
            raise ParseError(lineno, "expected four fields: L|X A|B <src> <dst>")
        tag, sys_t, src_t, dst_t = toks
        if tag == "L":
            kind = KIND_LIN
        elif tag == "X":
            kind = KIND_ALIAS
        else:
            raise ParseError(lineno, "edge tag must be L (lineage) or X (alias)")
        if sys_t not in (SYS_A, SYS_B):
            raise ParseError(lineno, "system tag must be A or B")
        src = parse_nat(src_t)
        dst = parse_nat(dst_t)
        if src is None:
            raise ParseError(lineno, "invalid source sample id")
        if dst is None:
            raise ParseError(lineno, "invalid target sample id")
        graph.edges.append(Edge(next_eid, src, dst, sys_t, kind))
        next_eid += 1
    return graph


def parse_graph_file(path: str) -> Graph:
    try:
        return parse_graph_text(read_ascii(path))
    except OSError as exc:
        raise ParseError(0, f"cannot read graph file: {exc}") from exc


# ---------------------------------------------------------------------------
# Certificate model and parser (mirror coq/Parse.v parse_cert)
# ---------------------------------------------------------------------------

@dataclass
class CycleCert:
    steps: List[int]


@dataclass
class Origin:
    node: int
    sys: str
    kind: str
    eid: int


@dataclass
class TopoCert:
    topo: List[int]
    topo_a: List[int]
    topo_b: List[int]
    origins: List[Origin]


Cert = Tuple[str, object]  # ("cycle", CycleCert) | ("topo", TopoCert)


def _parse_nat_tokens(tokens: List[str], lineno: int) -> List[int]:
    out: List[int] = []
    for tok in tokens:
        n = parse_nat(tok)
        if n is None:
            raise ParseError(lineno, "expected a non-negative integer")
        out.append(n)
    return out


def _parse_origin_groups(tokens: List[str], lineno: int) -> List[Origin]:
    if len(tokens) % 4 != 0:
        raise ParseError(lineno, "ORIGIN data must be groups of four tokens")
    origins: List[Origin] = []
    for i in range(0, len(tokens), 4):
        n_t, s_t, k_t, e_t = tokens[i:i + 4]
        node = parse_nat(n_t)
        eid = parse_nat(e_t)
        if node is None or eid is None:
            raise ParseError(lineno, "malformed ORIGIN group (want: node A|L|X eid)")
        if s_t not in (SYS_A, SYS_B):
            raise ParseError(lineno, "malformed ORIGIN group: system must be A or B")
        if k_t not in (KIND_LIN, KIND_ALIAS):
            raise ParseError(lineno, "malformed ORIGIN group: kind must be L or X")
        origins.append(Origin(node, s_t, k_t, eid))
    return origins


def parse_cert_text(text: str) -> Cert:
    lines = physical_lines(text)
    # Coq skip_blank for the header search: first non-blank line.
    nonblank = [(i + 1, raw.split()) for i, raw in enumerate(lines) if raw.split()]
    if not nonblank:
        raise ParseError(1, "empty certificate")
    hdr_lineno, hdr_toks = nonblank[0]
    if len(hdr_toks) != 1 or hdr_toks[0] != CERT_HEADER:
        raise ParseError(hdr_lineno, "certificate header must be LYNCERT/1")
    if len(nonblank) < 2:
        raise ParseError(2, "certificate missing KIND line")
    kind_lineno, kind_toks = nonblank[1]
    if len(kind_toks) != 2 or kind_toks[0] != "KIND":
        raise ParseError(kind_lineno, "second certificate line must be KIND TOPO|CYCLE")
    kind = kind_toks[1]

    # Body lines are the physical lines after the KIND line (Coq passes the
    # original tail with its physical line numbers; blanks are tolerated).
    kind_physical_index = None
    seen = 0
    for idx, raw in enumerate(lines):
        if raw.split():
            seen += 1
            if seen == 2:
                kind_physical_index = idx
                break
    body = lines[kind_physical_index + 1:]

    if kind == "CYCLE":
        steps: List[int] = []
        ended = False
        for off, raw in enumerate(body):
            lineno = kind_lineno + 1 + off  # approximate physical numbering
            toks = raw.split()
            if not toks:
                continue
            tag, vals = toks[0], toks[1:]
            if tag == "END":
                ended = True
                break
            if tag == "CYCLE":
                steps.extend(_parse_nat_tokens(vals, lineno))
            else:
                raise ParseError(lineno, "unexpected line in CYCLE certificate")
        if not ended:
            raise ParseError(len(lines) + 1, "certificate missing END")
        if not steps:
            raise ParseError(kind_lineno + 2, "cycle certificate has no steps")
        return ("cycle", CycleCert(steps))

    if kind == "TOPO":
        topo: List[int] = []
        topo_a: List[int] = []
        topo_b: List[int] = []
        origins: List[Origin] = []
        ended = False
        for off, raw in enumerate(body):
            lineno = kind_lineno + 1 + off
            toks = raw.split()
            if not toks:
                continue
            tag, vals = toks[0], toks[1:]
            if tag == "END":
                ended = True
                break
            if tag == "TOPO":
                topo = _parse_nat_tokens(vals, lineno)
            elif tag == "SYS_A":
                topo_a = _parse_nat_tokens(vals, lineno)
            elif tag == "SYS_B":
                topo_b = _parse_nat_tokens(vals, lineno)
            elif tag == "ORIGIN":
                origins = _parse_origin_groups(vals, lineno)
            else:
                raise ParseError(lineno, "unexpected line in TOPO certificate")
        if not ended:
            raise ParseError(len(lines) + 1, "certificate missing END")
        return ("topo", TopoCert(topo, topo_a, topo_b, origins))

    raise ParseError(2, "certificate KIND must be TOPO or CYCLE")


def parse_cert_file(path: str) -> Cert:
    try:
        return parse_cert_text(read_ascii(path))
    except OSError as exc:
        raise ParseError(0, f"cannot read certificate file: {exc}") from exc


# ---------------------------------------------------------------------------
# Independent certificate verification (same contract as coq/Check.v)
# ---------------------------------------------------------------------------

def first_rank(order: List[int]) -> Dict[int, int]:
    """build_rank: first-occurrence index (duplicates keep the first rank)."""
    rank: Dict[int, int] = {}
    for i, node in enumerate(order):
        if node not in rank:
            rank[node] = i
    return rank


def check_edges_increasing(edges: List[Edge], rank: Dict[int, int]) -> Optional[str]:
    for e in edges:
        rs = rank.get(e.src)
        rd = rank.get(e.dst)
        if rs is None or rd is None:
            return f"edge eid={e.eid} endpoints missing from rank order"
        if not rs < rd:
            return (f"rank violation on eid={e.eid} {e.src}->{e.dst} "
                    f"(rank {rs} not < {rd})")
    return None


def verify_cycle(graph: Graph, cert: CycleCert) -> Tuple[bool, str, List[Edge]]:
    steps = cert.steps
    if not steps:
        return False, "empty cycle steps", []
    emap = graph.edge_by_id()
    resolved: List[Edge] = []
    for eid in steps:
        e = emap.get(eid)
        if e is None:
            return False, f"cycle step references missing edge id {eid}", []
        resolved.append(e)
    for i in range(len(resolved) - 1):
        a, b = resolved[i], resolved[i + 1]
        if a.dst != b.src:
            return False, (f"adjacency break between step {i} (eid={a.eid} "
                           f"{a.src}->{a.dst}) and step {i+1} (eid={b.eid} "
                           f"{b.src}->{b.dst})"), resolved
    first, last = resolved[0], resolved[-1]
    if last.dst != first.src:
        return False, (f"cycle does not close: last eid={last.eid} ends at "
                       f"{last.dst}, first eid={first.eid} starts at {first.src}"), resolved
    return True, "closed directed walk", resolved


def verify_topo(graph: Graph, cert: TopoCert) -> Tuple[bool, str]:
    # Merged graph: exact node-set coverage + strictly increasing ranks.
    if set(cert.topo) != graph.endpoints():
        missing = sorted(graph.endpoints() - set(cert.topo))
        extra = sorted(set(cert.topo) - graph.endpoints())
        return False, f"merged TOPO node set mismatch (missing={missing[:8]} extra={extra[:8]})"
    reason = check_edges_increasing(graph.edges, first_rank(cert.topo))
    if reason:
        return False, "merged " + reason

    # Per-system lineage subgraphs (KindLin AND that system only).
    for system, order in ((SYS_A, cert.topo_a), (SYS_B, cert.topo_b)):
        lin = graph.lin_edges(system)
        expected_nodes = set()
        for e in lin:
            expected_nodes.add(e.src)
            expected_nodes.add(e.dst)
        if set(order) != expected_nodes:
            return False, f"Sys{system} lineage TOPO node set mismatch"
        reason = check_edges_increasing(lin, first_rank(order))
        if reason:
            return False, f"Sys{system} lineage " + reason

    # Origin witnesses: each must name a real edge with matching tags and an
    # endpoint equal to the witnessed sample; every TOPO node must be covered.
    emap = graph.edge_by_id()
    origin_nodes = set()
    for o in cert.origins:
        origin_nodes.add(o.node)
        e = emap.get(o.eid)
        if e is None:
            return False, f"origin for node {o.node} references missing eid {o.eid}"
        if e.sys != o.sys or e.kind != o.kind:
            return False, (f"origin node {o.node} eid={o.eid} tag mismatch: "
                           f"cert says {o.sys}/{o.kind}, edge is {e.sys}/{e.kind}")
        if o.node != e.src and o.node != e.dst:
            return False, (f"origin node {o.node} is not an endpoint of "
                           f"eid={o.eid} ({e.src}->{e.dst})")
    uncovered = set(cert.topo) - origin_nodes
    if uncovered:
        return False, f"TOPO nodes without origin witness: {sorted(uncovered)[:8]}"
    return True, f"topo valid: nodes={len(cert.topo)} origins={len(cert.origins)}"


def verify_cert(graph: Graph, cert: Cert) -> Tuple[bool, str, Optional[List[Edge]]]:
    kind, body = cert
    if kind == "cycle":
        ok, reason, edges = verify_cycle(graph, body)  # type: ignore[arg-type]
        return ok, reason, edges
    ok, reason = verify_topo(graph, body)  # type: ignore[arg-type]
    return ok, reason, None


# ---------------------------------------------------------------------------
# Independent decision procedure (Kahn + greedy forward cycle walk)
# ---------------------------------------------------------------------------

def kahn_decision(graph: Graph) -> Tuple[bool, List[int]]:
    """Return (is_acyclic, order_or_residual).

    Deterministic stack Kahn over sorted initial zero-indegree nodes.  Uses
    plain dicts/lists -- an independent implementation from the Coq AVL one.
    """
    adj: Dict[int, List[Edge]] = {}
    indeg: Dict[int, int] = {n: 0 for n in graph.endpoints()}
    for e in graph.edges:
        adj.setdefault(e.src, []).append(e)
        indeg[e.dst] = indeg.get(e.dst, 0) + 1
        indeg.setdefault(e.src, indeg.get(e.src, 0))
    zero = sorted(n for n, d in indeg.items() if d == 0)
    stack = zero  # LIFO; any zero node is a valid next choice
    order: List[int] = []
    while stack:
        u = stack.pop()
        order.append(u)
        for e in adj.get(u, []):
            indeg[e.dst] -= 1
            if indeg[e.dst] == 0:
                stack.append(e.dst)
    if len(order) == len(indeg):
        return True, order
    return False, [n for n in indeg if indeg[n] > 0 or n not in order]


def greedy_cycle_walk(graph: Graph, starts: List[int]) -> Optional[List[int]]:
    """Greedy first-edge forward walk with a visited-position map.

    Mirrors the *specification* of a simple closed-walk extraction but is
    written independently (dict adjacency in input order).  Tries each start.
    Returns ordered eids of a closed walk, or None.
    """
    first_out: Dict[int, Edge] = {}
    for e in graph.edges:  # input order wins, like Coq ref_first_out
        if e.src not in first_out:
            first_out[e.src] = e
    for start in starts:
        vis: List[int] = [start]
        pos: Dict[int, int] = {start: 0}
        steps: List[int] = []
        cur = start
        for _ in range(len(graph.edges) + 2):
            e = first_out.get(cur)
            if e is None:
                break
            steps.append(e.eid)
            if e.dst in pos:
                k = pos[e.dst]
                return steps[k:]  # edges from the repeat point plus... see note
            pos[e.dst] = len(vis)
            vis.append(e.dst)
            cur = e.dst
    return None


def decide_graph(graph: Graph) -> Tuple[str, object]:
    acyclic, order_or_residual = kahn_decision(graph)
    if acyclic:
        return "topo", order_or_residual
    # Independent witness extraction over the residual-ish node set.  Try all
    # nodes (the greedy walk is cheap on the tested shapes and on 100k rings
    # because each ring node has one outgoing ring edge).
    steps = greedy_cycle_walk(graph, sorted(graph.endpoints()))
    if steps is None:
        # Fallback: DFS-free residual walk via incoming edges; report failure.
        return "error", "cycle extraction failed"
    return "cycle", steps


def tag_counts(edges: List[Edge]) -> Dict[str, int]:
    counts = {"LA": 0, "XA": 0, "LB": 0, "XB": 0}
    for e in edges:
        counts[e.kind + e.sys] += 1
    return counts


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------

def _cmd_decide(path: str) -> int:
    graph = parse_graph_file(path)
    kind, payload = decide_graph(graph)
    if kind == "topo":
        order = payload  # type: ignore[assignment]
        print(f"PYREF DECISION TOPO nodes={len(order)}")
        print("PYREF TOPO_ORDER " + " ".join(str(n) for n in order))
        return 0
    if kind == "cycle":
        steps = payload  # type: ignore[assignment]
        emap = graph.edge_by_id()
        resolved = [emap[i] for i in steps if i in emap]
        counts = tag_counts(resolved)
        print(f"PYREF DECISION CYCLE length={len(steps)}")
        print("PYREF CYCLE_STEPS " + " ".join(str(i) for i in steps))
        print(f"PYREF CYCLE_COUNTS LA={counts['LA']} XA={counts['XA']} "
              f"LB={counts['LB']} XB={counts['XB']}")
        for i, e in enumerate(resolved):
            print(f"PYREF WALK {i} EID {e.eid} {e.kind}@{e.sys} "
                  f"{e.src} -> {e.dst}")
        return 0
    print(f"PYREF DECISION ERROR {payload}")
    return 1


def _cmd_verify(gpath: str, cpath: str) -> int:
    graph = parse_graph_file(gpath)
    cert = parse_cert_file(cpath)
    ok, reason, resolved = verify_cert(graph, cert)
    if ok:
        if cert[0] == "cycle":
            steps = cert[1].steps  # type: ignore[attr-defined]
            counts = tag_counts(resolved or [])
            print("PYREF VERIFY ACCEPT CYCLE "
                  f"steps={len(steps)} LA={counts['LA']} XA={counts['XA']} "
                  f"LB={counts['LB']} XB={counts['XB']}")
        else:
            c = cert[1]  # type: ignore[assignment]
            print(f"PYREF VERIFY ACCEPT TOPO nodes={len(c.topo)} "
                  f"origins={len(c.origins)}")
        return 0
    print(f"PYREF VERIFY REJECT {reason}")
    return 2


def main(argv: List[str]) -> int:
    if len(argv) >= 2 and argv[1] in ("-h", "--help", "help"):
        print(__doc__)
        return 0
    if len(argv) < 2:
        print("usage: lineage_ref.py decide <graph.lyn> | verify <graph> <cert>",
              file=sys.stderr)
        return 1
    cmd = argv[1]
    try:
        if cmd == "decide":
            if len(argv) != 3:
                print("usage: lineage_ref.py decide <graph.lyn>", file=sys.stderr)
                return 1
            return _cmd_decide(argv[2])
        if cmd in ("verify", "check"):
            if len(argv) != 4:
                print("usage: lineage_ref.py verify <graph.lyn> <cert.lyncert>",
                      file=sys.stderr)
                return 1
            return _cmd_verify(argv[2], argv[3])
        print(f"unknown command: {cmd}", file=sys.stderr)
        return 1
    except ParseError as exc:
        print(f"PYREF PARSE ERROR LINE {exc.line} MESSAGE {exc.message}")
        return 1
    except OSError as exc:
        print(f"PYREF IO ERROR {exc}")
        return 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
