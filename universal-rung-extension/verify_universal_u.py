#!/usr/bin/env python3
"""
Standalone zero-dependency verifier for Universal Theorem U (Symbolic Ladder Doubling).

Theorem U (Free-Complement Circuits U_2 = {AND, OR, free NOT}):
  Let T(t, b, z) be any graph cover function with two distinguished boundary vertices v_t, v_b
  (each having a unique external bit in z; t appears only in v_t's clause and b only in v_b's clause)
  such that T(a_t, a_b, z) is non-constant for all (a_t, a_b) in {0, 1}^2 and T(0, 0, 1) = 1.
  Suppose relative to B0 = B(T(0, 0)):
    (H1) B(T(0, 0)) >= B0,  B(T(1, 0)) >= B0 - 3,  B(T(0, 1)) >= B0 - 3,  B(T(1, 1)) >= B0 - 5;
    (H2) B((v | t) & T(t, 0)) >= B0 + 3  (pendant attached to v_t costs +3);
    (H3) B((v | b) & T(0, b)) >= B0 + 2  (pendant attached to v_b costs >= +2; unconditional).
  Then attaching one full ladder rung to (v_t, v_b),
    T'(r, e0, e1, t, b, z) = (r | e0 | t) & (r | e1 | b) & T(t, b, z),
  satisfies B(T') >= B0 + 7.

Specializations:
  - T = F_k (k >= 2): P(k) >= S(k) + 3  ==>  S(k+1) >= S(k) + 7.
  - T = P_k (k >= 2): D_unbal(k) >= P(k) + 3  ==>  P(k+1) >= P(k) + 7.
  - Combined with the 3-line Pendant UB Lemma B(G + pendant) <= B(G) + 3:
      If S(k) = 7k - 5 and B(D_unbal(k)) >= 7k + 1 (k >= 2), then
      P(k) = 7k - 2, S(k+1) = 7(k+1) - 5, P(k+1) = 7(k+1) - 2, and S(k+2) = 7(k+2) - 5!
"""

import json
import sys
from pathlib import Path

TAIL_LB = {(0, 0): 0, (1, 0): -3, (0, 1): -3, (1, 1): -5}
PEND_T_LB = 3
PEND_B_LB = 2


def popcount(x: int) -> int:
    return x.bit_count()


def normalize_clauses(clauses):
    for c in clauses:
        if c == 0:
            return [0], True
    cs = sorted(set(clauses), key=lambda c: (popcount(c), c))
    keep = []
    for c in cs:
        if not any((k & c) == k for k in keep):
            keep.append(c)
    return keep, False


def ess_mask(state):
    m = 0
    for c in state["clauses"]:
        m |= c
    if state["t_val"] == -1 and state["t_var"] >= 0:
        m |= 1 << state["t_var"]
    if state["b_val"] == -1 and state["b_var"] >= 0:
        m |= 1 << state["b_var"]
    return m


def restrict_state(state, v: int, val: int):
    bit = 1 << v
    if val == 1:
        nc = [c for c in state["clauses"] if not (c & bit)]
    else:
        nc = [c & ~bit for c in state["clauses"]]
    nc, dead = normalize_clauses(nc)
    assert not dead, f"Unexpected CONST0 restriction v={v}, val={val}"
    tv, bv = state["t_var"], state["b_var"]
    tval, bval = state["t_val"], state["b_val"]
    if v == tv:
        tval, tv = val, -1
    if v == bv:
        bval, bv = val, -1
    return {"clauses": nc, "t_var": tv, "b_var": bv, "t_val": tval, "b_val": bval}


def is_read_once_pure(clauses):
    clauses, dead = normalize_clauses(clauses)
    assert not dead
    m = 0
    for c in clauses:
        m |= c
    vars_list = [i for i in range(64) if (m >> i) & 1]
    n = len(vars_list)
    if n <= 1:
        return True
    loc = {v: i for i, v in enumerate(vars_list)}
    adj = [0] * n
    for c in clauses:
        cm = 0
        for v in vars_list:
            if (c >> v) & 1:
                cm |= 1 << loc[v]
        for i in range(n):
            if (cm >> i) & 1:
                adj[i] |= cm & ~(1 << i)
    all_mask = (1 << n) - 1
    # Connected components in co-occurrence graph (AND decomposition)
    vis, q = 1, 1
    while q:
        u = (q & -q).bit_length() - 1
        q &= q - 1
        nxt = adj[u] & ~vis
        vis |= nxt
        q |= nxt
    if vis != all_mask:
        gm = sum(1 << vars_list[i] for i in range(n) if (vis >> i) & 1)
        c1 = [c for c in clauses if c & gm]
        c2 = [c for c in clauses if not (c & gm)]
        return is_read_once_pure(c1) and is_read_once_pure(c2)
    # Co-connected components (OR decomposition)
    cvis, cq = 1, 1
    while cq:
        u = (cq & -cq).bit_length() - 1
        cq &= cq - 1
        nxt = (~adj[u] & all_mask) & ~cvis
        cvis |= nxt
        cq |= nxt
    if cvis == all_mask:
        return False
    mA = sum(1 << vars_list[i] for i in range(n) if (cvis >> i) & 1)
    mB = sum(1 << vars_list[i] for i in range(n) if not ((cvis >> i) & 1))
    cA, cB = set(), set()
    for c in clauses:
        a, b = c & mA, c & mB
        if not a or not b:
            return False
        cA.add(a)
        cB.add(b)
    if len(cA) * len(cB) != len(clauses):
        return False
    nA, _ = normalize_clauses(list(cA))
    nB, _ = normalize_clauses(list(cB))
    if len(nA) != len(cA) or len(nB) != len(cB):
        return False
    return is_read_once_pure(nA) and is_read_once_pure(nB)


def verify(cert_path: Path):
    nodes = {}
    rule_counts = {}
    for line in cert_path.read_text().splitlines():
        if not line.strip():
            continue
        rec = json.loads(line)
        nid = rec["id"]
        st = rec["state"]
        # Verify state is normalized
        norm_c, dead = normalize_clauses(st["clauses"])
        assert not dead and norm_c == st["clauses"], f"Node {nid}: non-normalized clauses"
        tgt = rec["target"]
        rule = rec["rule"]
        rule_counts[rule] = rule_counts.get(rule, 0) + 1

        if rule == "BASE_TAIL":
            assert st["clauses"] == [] and st["t_val"] in (0, 1) and st["b_val"] in (0, 1)
            lb = TAIL_LB[(st["t_val"], st["b_val"])]
            assert lb >= tgt
        elif rule == "BASE_TAIL_RESTR":
            et = 1 if st["t_val"] == -1 else st["t_val"]
            eb = 1 if st["b_val"] == -1 else st["b_val"]
            assert rec["et"] == et and rec["eb"] == eb
            assert TAIL_LB[(et, eb)] >= tgt
        elif rule == "BASE_PEND_T":
            assert len(st["clauses"]) == 1 and popcount(st["clauses"][0]) == 2
            assert st["t_val"] == -1 and st["t_var"] >= 0 and ((st["clauses"][0] >> st["t_var"]) & 1)
            assert st["b_val"] == 0 and PEND_T_LB >= tgt
        elif rule == "BASE_PEND_B":
            assert len(st["clauses"]) == 1 and popcount(st["clauses"][0]) == 2
            assert st["b_val"] == -1 and st["b_var"] >= 0 and ((st["clauses"][0] >> st["b_var"]) & 1)
            assert st["t_val"] == 0 and PEND_B_LB >= tgt
        elif rule == "REDUCE_UNIT":
            v = rec["v"]
            assert (1 << v) in st["clauses"], f"Node {nid}: not a unit clause"
            ch = nodes[rec["child"]]
            assert ch["state"] == restrict_state(st, v, 1) and ch["target"] >= tgt - 1
        elif rule == "REDUCE_BND_DUP":
            v = rec["v"]
            pre_mask = 0
            for c in st["clauses"]:
                pre_mask |= c
            assert ((v == st["t_var"] and st["t_val"] == -1) or (v == st["b_var"] and st["b_val"] == -1))
            assert not ((pre_mask >> v) & 1), f"Node {nid}: bnd var still in prefix clauses"
            ch = nodes[rec["child"]]
            assert ch["state"] == restrict_state(st, v, 0) and ch["target"] >= tgt - 1
        elif rule == "REDUCE_DUP":
            v, twin = rec["v"], rec["twin"]
            assert v != twin and v not in (st["t_var"], st["b_var"]) and twin not in (st["t_var"], st["b_var"])
            sig_v = [i for i, c in enumerate(st["clauses"]) if (c >> v) & 1]
            sig_t = [i for i, c in enumerate(st["clauses"]) if (c >> twin) & 1]
            assert len(sig_v) > 0 and sig_v == sig_t
            ch = nodes[rec["child"]]
            assert ch["state"] == restrict_state(st, v, 0) and ch["target"] >= tgt - 1
        elif rule == "REDUCE_RO_COMP":
            gm = rec["comp_mask"]
            bnd_mask = 0
            if st["t_val"] == -1 and st["t_var"] >= 0:
                bnd_mask |= 1 << st["t_var"]
            if st["b_val"] == -1 and st["b_var"] >= 0:
                bnd_mask |= 1 << st["b_var"]
            assert (gm & bnd_mask) == 0, "RO component touches boundary var"
            comp = [c for c in st["clauses"] if c & gm]
            rest = [c for c in st["clauses"] if not (c & gm)]
            comp_m, rest_m = 0, 0
            for c in comp:
                comp_m |= c
            for c in rest:
                rest_m |= c
            assert comp_m == gm and (comp_m & rest_m) == 0 and is_read_once_pure(comp)
            k = popcount(gm)
            assert rec["k"] == k
            exp_rest = dict(st, clauses=rest)
            ch = nodes[rec["child"]]
            assert ch["state"] == exp_rest and ch["target"] >= tgt - k
        elif rule == "PIN_1":
            v, val = rec["v"], rec["val"]
            assert (ess_mask(st) >> v) & 1
            ch = nodes[rec["child"]]
            assert ch["state"] == restrict_state(st, v, val) and ch["target"] >= tgt - 1
        elif rule == "FANOUT_2_SPLIT":
            v = rec["v"]
            assert (ess_mask(st) >> v) & 1
            c0, c1 = nodes[rec["c0"]], nodes[rec["c1"]]
            assert c0["state"] == restrict_state(st, v, 0) and c0["target"] >= tgt - 2
            assert c1["state"] == restrict_state(st, v, 1) and c1["target"] >= tgt - 2
        elif rule == "F1_PAIR_CASCADE":
            v1, a1, v2, a2 = rec["v1"], rec["a1"], rec["v2"], rec["a2"]
            assert v1 != v2 and ((ess_mask(st) >> v1) & 1) and ((ess_mask(st) >> v2) & 1)
            # Witnesses forcing fanout(v1)=1 (controlling a1) and fanout(v2)=1 (controlling a2)
            w1, w2 = nodes[rec["w1"]], nodes[rec["w2"]]
            assert w1["state"] == restrict_state(st, v1, 1 - a1) and w1["target"] >= tgt - 2
            assert w2["state"] == restrict_state(st, v2, 1 - a2) and w2["target"] >= tgt - 2
            fa1 = restrict_state(st, v1, a1)
            ga2 = restrict_state(st, v2, a2)
            fa1n = restrict_state(st, v1, 1 - a1)
            # Check same-gate g1 == g2 case
            if rec["same_kind"] == "IMPOSSIBLE":
                # Must differ as functions (either fa1 depends on v2, ga2 depends on v1, or fa1 != ga2)
                assert ((ess_mask(fa1) >> v2) & 1) or ((ess_mask(ga2) >> v1) & 1) or (fa1 != ga2)
            elif rec["same_kind"] == "CTRL_2":
                sc = nodes[rec["same_ch"]]
                assert sc["state"] == fa1 and sc["target"] >= tgt - 2
            elif rec["same_kind"] == "NCTRL_1":
                sc = nodes[rec["same_ch"]]
                assert sc["state"] == restrict_state(fa1n, v2, 1 - a2) and sc["target"] >= tgt - 1
            else:
                raise AssertionError(f"Unknown same_kind {rec['same_kind']}")
            # Check distinct-gate g1 != g2 case
            nk = rec["neq_kind"]
            if nk == "AN_3":
                c = nodes[rec["n1"]]
                assert c["state"] == restrict_state(fa1, v2, 1 - a2) and c["target"] >= tgt - 3
            elif nk == "NA_3":
                c = nodes[rec["n1"]]
                assert c["state"] == restrict_state(fa1n, v2, a2) and c["target"] >= tgt - 3
            elif nk == "NN_2":
                c = nodes[rec["n1"]]
                assert c["state"] == restrict_state(fa1n, v2, 1 - a2) and c["target"] >= tgt - 2
            elif nk == "AA_4":
                c1, c2, c3 = nodes[rec["n1"]], nodes[rec["n2"]], nodes[rec["n3"]]
                assert c1["state"] == fa1 and c1["target"] >= tgt - 3
                assert c2["state"] == ga2 and c2["target"] >= tgt - 3
                assert c3["state"] == restrict_state(fa1, v2, a2) and c3["target"] >= tgt - 4
            else:
                raise AssertionError(f"Unknown neq_kind {nk}")
        else:
            raise AssertionError(f"Unknown rule {rule}")

        nodes[nid] = rec

    root = nodes[max(nodes)]
    expected_root = {
        "clauses": [(1 << 0) | (1 << 1) | (1 << 3), (1 << 0) | (1 << 2) | (1 << 4)],
        "t_var": 3, "b_var": 4, "t_val": -1, "b_val": -1,
    }
    assert root["state"] == expected_root and root["target"] == 7
    print(f"VERIFIED Universal Theorem U: {len(nodes)} proof nodes, target = B0 + {root['target']}")
    print("Rule breakdown:", rule_counts)


if __name__ == "__main__":
    p = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("universal_theorem_u.jsonl")
    verify(p)
