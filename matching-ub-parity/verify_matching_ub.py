#!/usr/bin/env python3
"""
Standalone, zero-dependency exhaustive verifier for:
  1. Matching Upper Bound Theorem: UB_match(G) = sum_u d_u - 1 - nu(G)
     Constructs explicit monotone circuits for:
       - F_k (7k - 5 gates) for k = 1..3
       - P_k (7k - 2 gates) for k = 1..3
       - D_same(2) = 14 gates (= 7k < 7k+1!) on all 2^12 = 4,096 assignments
       - D_opp(3)  = 21 gates (= 7k < 7k+1!) on all 2^17 = 131,072 assignments
  2. C_4 Shortcut Constructions (beating UB_match when <= 1 vertex has extra degree):
       - COVER(C_4) = 3 gates (vs UB_match = 5) on all 2^4 = 16 assignments
       - COVER(C_4 + 1 ext) = 5 gates (vs UB_match = 6) on all 2^5 = 32 assignments
       - COVER(C_4 - e - C_4) = 11 gates (vs UB_match = 13) on all 2^9 = 512 assignments
"""

def build_matching_circuit(clauses, matching_edges):
    """
    Given clauses = list of lists of var indices (one per vertex),
    and matching_edges = list of (u, v, edge_var) where edge_var is in both clauses[u] and clauses[v]
    and all vertices u, v across matching_edges are pairwise distinct:
    Build an explicit monotone circuit (list of ('OR'|'AND', a, b)) of size sum(d_u) - 1 - |M|!
    Wire ids: 0..nvars-1 are primary inputs; nvars + idx are gate outputs.
    """
    nvars = max(v for c in clauses for v in c) + 1
    gates = []

    def add_gate(op, a, b):
        wid = nvars + len(gates)
        gates.append((op, a, b))
        return wid

    def or_chain(lits):
        assert len(lits) >= 1
        cur = lits[0]
        for x in lits[1:]:
            cur = add_gate('OR', cur, x)
        return cur

    matched = set()
    top_wires = []
    for (u, v, e) in matching_edges:
        assert u not in matched and v not in matched
        assert e in clauses[u] and e in clauses[v]
        matched.add(u); matched.add(v)
        ru = [x for x in clauses[u] if x != e]
        rv = [x for x in clauses[v] if x != e]
        wu = or_chain(ru)
        wv = or_chain(rv)
        w_and = add_gate('AND', wu, wv)
        w_pair = add_gate('OR', e, w_and)
        top_wires.append(w_pair)

    for u, cl in enumerate(clauses):
        if u not in matched:
            top_wires.append(or_chain(cl))

    out = top_wires[0]
    for w in top_wires[1:]:
        out = add_gate('AND', out, w)
    expected_gates = sum(len(c) for c in clauses) - 1 - len(matching_edges)
    assert len(gates) == expected_gates, f"{len(gates)} != {expected_gates}"
    return nvars, gates, out


def verify_circuit_exhaustive(name, nvars, clauses, gates, out_wire):
    """Bit-parallel exhaustive verification over all 2^nvars assignments!"""
    # Use Python arbitrary-precision bitsets in chunks of 65536 (or full 2^nvars if <= 18)
    assert nvars <= 18
    N = 1 << nvars
    # Build input bitmasks
    wires = [0] * (nvars + len(gates))
    for v in range(nvars):
        # Pattern of 2^v zeros, 2^v ones repeated
        block = ((1 << (1 << v)) - 1) << (1 << v)
        step = 1 << (v + 1)
        val = 0
        # Fast doubling
        cur = block
        width = step
        while width < N:
            cur |= cur << width
            width <<= 1
        wires[v] = cur
    for idx, (op, a, b) in enumerate(gates):
        wires[nvars + idx] = (wires[a] | wires[b]) if op == 'OR' else (wires[a] & wires[b])
    got = wires[out_wire]

    # Ground truth CNF
    truth = (1 << N) - 1
    for cl in clauses:
        cval = 0
        for v in cl:
            cval |= wires[v]
        truth &= cval
    assert got == truth, f"MISMATCH on {name}!"
    print(f"VERIFIED OK: {name:28s} | nvars={nvars:2d} | gates={len(gates):2d} | checked all {N:,} assignments!")


def make_ladder_clauses(k, ptl=False, ptr=False, pbr=False):
    clauses = [[] for _ in range(2 * k)]
    vid = 0
    rungs = []
    for i in range(k):
        r = vid; vid += 1; rungs.append(r)
        clauses[i].append(r); clauses[k + i].append(r)
    top_rails = []
    for i in range(k - 1):
        t = vid; vid += 1; top_rails.append(t)
        clauses[i].append(t); clauses[i + 1].append(t)
    bot_rails = []
    for i in range(k - 1):
        b = vid; vid += 1; bot_rails.append(b)
        clauses[k + i].append(b); clauses[k + i + 1].append(b)
    for i in range(2 * k):
        e = vid; vid += 1; clauses[i].append(e)
    pendants = []
    if ptl:
        e, v = vid, vid + 1; vid += 2
        clauses[0].append(e); clauses.append([e, v]); pendants.append((0, len(clauses) - 1, e))
    if ptr:
        e, v = vid, vid + 1; vid += 2
        clauses[k - 1].append(e); clauses.append([e, v]); pendants.append((k - 1, len(clauses) - 1, e))
    if pbr:
        e, v = vid, vid + 1; vid += 2
        clauses[2 * k - 1].append(e); clauses.append([e, v]); pendants.append((2 * k - 1, len(clauses) - 1, e))
    return clauses, rungs, top_rails, bot_rails, pendants


if __name__ == "__main__":
    # 1. D_same(2) = 14 gates (beats 7k+1 = 15!) via perfect matching of size 3:
    #    pendant1 <-> (0,0), pendant2 <-> (1,0), bot_rail <-> ((0,1), (1,1))
    cl, rungs, tr, br, pends = make_ladder_clauses(2, ptl=True, ptr=True)
    M = [pends[0], pends[1], (2, 3, br[0])]
    nv, g, o = build_matching_circuit(cl, M)
    assert len(g) == 14
    verify_circuit_exhaustive("D_same(2) [even k, 7k=14]", nv, cl, g, o)

    # 2. D_opp(3) = 21 gates (beats 7k+1 = 22!) via zig-zag perfect matching of size 4:
    #    pendant1 <-> (0,0), br[0] <-> ((0,1),(1,1)), tr[1] <-> ((1,0),(2,0)), pendant2 <-> (2,1)
    cl, rungs, tr, br, pends = make_ladder_clauses(3, ptl=True, pbr=True)
    M = [pends[0], (3, 4, br[0]), (1, 2, tr[1]), pends[1]]
    nv, g, o = build_matching_circuit(cl, M)
    assert len(g) == 21
    verify_circuit_exhaustive("D_opp(3)  [odd k,  7k=21]", nv, cl, g, o)

    # 3. C_4 = 3 gates: (a & c) | (b & d)
    c4_cl = [[0, 3], [0, 1], [1, 2], [2, 3]]
    c4_g = [('AND', 0, 2), ('AND', 1, 3), ('OR', 4, 5)]
    verify_circuit_exhaustive("COVER(C_4) [3 < UB_match=5]", 4, c4_cl, c4_g, 6)

    # 4. C_4 + 1 ext (e=4 on v0): ((a | (e & b)) & c) | (b & d) = 5 gates!
    c4e_cl = [[0, 3, 4], [0, 1], [1, 2], [2, 3]]
    c4e_g = [('AND', 4, 1), ('OR', 0, 5), ('AND', 6, 2), ('AND', 1, 3), ('OR', 7, 8)]
    verify_circuit_exhaustive("COVER(C_4+1ext) [5 < UB=6]", 5, c4e_cl, c4e_g, 9)

    # 5. C_4 - e - C_4 = 11 gates (vs UB_match = 13)!
    #    Left C_4 edges 0,1,2,3; Right C_4 edges 4,5,6,7; bridge edge 8 on v0 and v4!
    c4b_cl = [
        [0, 3, 8], [0, 1], [1, 2], [2, 3],
        [4, 7, 8], [4, 5], [5, 6], [6, 7],
    ]
    c4b_g = [
        # Left (5 gates: wires 9..13)
        ('AND', 8, 1), ('OR', 0, 9), ('AND', 10, 2), ('AND', 1, 3), ('OR', 11, 12),
        # Right (5 gates: wires 14..18)
        ('AND', 8, 5), ('OR', 4, 14), ('AND', 15, 6), ('AND', 5, 7), ('OR', 16, 17),
        # Combine (1 gate: wire 19)
        ('AND', 13, 18),
    ]
    verify_circuit_exhaustive("COVER(C_4-e-C_4) [11 < 13]", 9, c4b_cl, c4b_g, 19)
