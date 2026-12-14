#!/usr/bin/env python3
"""
Standalone, zero-dependency verifier (v2) for exact Boolean circuit lower-bound certificates
in either the free-complement binary basis B(f) or the monotone binary basis B_mon(f).

Supports all v1 rules (BASE_CONST, BASE_ESS, BASE_NON_RO, REDUCE_UNIT, REDUCE_DUP,
REDUCE_RO_COMP, PIN_1, SPLIT_2, FIRST_GATE [CTRL_X/Y, NCTRL_X/Y, SPLIT_POL_X/Y,
PAIR_XY, MON_DICHOT_5]) PLUS two new Round-2 rules:
  - FIRST_GATE witness kind SAME_POL_5 (5-Gate Same-Polarity Pair Lemma, FC & MON)
  - Standalone rule F1_PAIR_CASCADE (Fanout-1 Pair Cascade Lemma, FC & MON)
"""
import json
import sys
from collections import deque


def normalize_cnf(clauses):
    cl = [frozenset(c) for c in clauses]
    for c in cl:
        if len(c) == 0:
            return (frozenset(),)
    if not cl:
        return ()
    cl = sorted(set(cl), key=lambda c: (len(c), sorted(c)))
    keep = []
    for c in cl:
        if not any(k <= c for k in keep):
            keep.append(c)
    keep.sort(key=lambda c: (len(c), sorted(c)))
    return tuple(keep)


def is_const(cnf):
    return len(cnf) == 0 or (len(cnf) == 1 and len(cnf[0]) == 0)


def ess_vars(cnf):
    if is_const(cnf):
        return []
    s = set()
    for c in cnf:
        s.update(c)
    return sorted(s)


def restrict_var(cnf, v, val):
    if val == 1:
        return normalize_cnf([c for c in cnf if v not in c])
    return normalize_cnf([c - {v} for c in cnf])


def apply_perm(cnf, perm):
    ev = ess_vars(cnf)
    if len(perm) != len(ev) or set(perm.keys()) != set(ev) or len(set(perm.values())) != len(ev):
        raise ValueError("Invalid permutation bijection")
    return normalize_cnf([frozenset(perm[v] for v in c) for c in cnf])


def is_read_once(cnf):
    ev = ess_vars(cnf)
    n = len(ev)
    if n <= 1:
        return True
    adj = {v: set() for v in ev}
    for c in cnf:
        for u in c:
            adj[u].update(c - {u})
    vis = {ev[0]}
    q = deque([ev[0]])
    while q:
        u = q.popleft()
        for w in adj[u]:
            if w not in vis:
                vis.add(w)
                q.append(w)
    if len(vis) < n:
        f1 = normalize_cnf([c for c in cnf if c & vis])
        f2 = normalize_cnf([c for c in cnf if not (c & vis)])
        return is_read_once(f1) and is_read_once(f2)
    ev_set = set(ev)
    cvis = {ev[0]}
    q = deque([ev[0]])
    while q:
        u = q.popleft()
        for w in ev_set - adj[u] - {u}:
            if w not in cvis:
                cvis.add(w)
                q.append(w)
    if len(cvis) == n:
        return False
    maskA, maskB = cvis, ev_set - cvis
    cA, cB = set(), set()
    for c in cnf:
        a, b = c & maskA, c & maskB
        if not a or not b:
            return False
        cA.add(a); cB.add(b)
    if len(cA) * len(cB) != len(cnf):
        return False
    fA, fB = normalize_cnf(cA), normalize_cnf(cB)
    if len(fA) != len(cA) or len(fB) != len(cB):
        return False
    return is_read_once(fA) and is_read_once(fB)


def match_child(sub_cnf, child_ref, verified):
    if isinstance(child_ref, int):
        cid, perm = child_ref, None
    else:
        cid, raw_perm = child_ref
        perm = {int(k): int(v) for k, v in raw_perm.items()}
    if cid not in verified:
        raise ValueError(f"Reference to unverified or forward node {cid}")
    target_cnf, target_lb = verified[cid]
    mapped = sub_cnf if perm is None else apply_perm(sub_cnf, perm)
    if mapped != target_cnf:
        raise ValueError(f"Child CNF mismatch for node {cid}")
    return target_lb


def verify_file(path):
    with open(path, "r") as f:
        header = json.loads(f.readline())
        mode = header["mode"]
        assert mode in ("free_complement", "monotone"), f"Invalid mode: {mode}"
        expected_root_cnf = normalize_cnf(header["root_clauses"])
        expected_target = int(header["target"])

        verified = {}
        rule_counts = {}
        total_first_gate_cases = 0

        for line in f:
            line = line.strip()
            if not line:
                continue
            rec = json.loads(line)
            nid = int(rec["id"])
            assert nid not in verified, f"Duplicate node id {nid}"
            cnf = normalize_cnf(rec["clauses"])
            lb = int(rec["lb"])
            rule = rec["rule"]
            args = rec.get("args", {})
            rule_counts[rule] = rule_counts.get(rule, 0) + 1

            ev = ess_vars(cnf)
            nev = len(ev)

            if rule == "BASE_CONST":
                assert lb <= 0
            elif rule == "BASE_ESS":
                assert not is_const(cnf) and nev >= 1 and lb <= nev - 1
            elif rule == "BASE_NON_RO":
                assert not is_const(cnf) and nev >= 4 and not is_read_once(cnf) and lb <= nev
            elif rule == "REDUCE_UNIT":
                v = int(args["v"])
                assert len(cnf) >= 2 and frozenset([v]) in cnf
                clb = match_child(restrict_var(cnf, v, 1), args["child"], verified)
                assert lb <= clb + 1
            elif rule == "REDUCE_DUP":
                u, v = int(args["u"]), int(args["v"])
                assert u != v and u in ev and v in ev
                assert [i for i, c in enumerate(cnf) if u in c] == [i for i, c in enumerate(cnf) if v in c]
                clb = match_child(restrict_var(cnf, v, 0), args["child"], verified)
                assert lb <= clb + 1
            elif rule == "REDUCE_RO_COMP":
                comp_vars = set(int(x) for x in args["comp_vars"])
                assert len(comp_vars) >= 1 and comp_vars < set(ev)
                comp_cl = [c for c in cnf if c & comp_vars]
                rest_cl = [c for c in cnf if not (c & comp_vars)]
                assert len(comp_cl) >= 1 and len(rest_cl) >= 1
                for c in comp_cl:
                    assert c <= comp_vars
                comp_cnf, rest_cnf = normalize_cnf(comp_cl), normalize_cnf(rest_cl)
                assert len(ess_vars(comp_cnf)) == len(comp_vars) and is_read_once(comp_cnf)
                clb = match_child(rest_cnf, args["child"], verified)
                assert lb <= clb + len(comp_vars)
            elif rule == "PIN_1":
                v, val = int(args["v"]), int(args["val"])
                assert nev >= 2 and v in ev and val in (0, 1)
                clb = match_child(restrict_var(cnf, v, val), args["child"], verified)
                assert lb <= clb + 1
            elif rule == "SPLIT_2":
                v = int(args["v"])
                assert v in ev
                sub0, sub1 = restrict_var(cnf, v, 0), restrict_var(cnf, v, 1)
                assert not is_const(sub0) and not is_const(sub1)
                clb0 = match_child(sub0, args["child0"], verified)
                clb1 = match_child(sub1, args["child1"], verified)
                assert lb <= min(clb0, clb1) + 2
            elif rule == "F1_PAIR_CASCADE":
                # Unconditional Fanout-1 Pair Cascade Lemma on two distinct essential variables (v1, v2):
                #   1. Both f|_{v1=1-a1} >= lb-2 and f|_{v2=1-a2} >= lb-2 (forcing fanout(v1)=1 ctrl a1
                #      and fanout(v2)=1 ctrl a2 in any circuit of size < lb; requires both 0/1 cofactors non-const).
                #   2. Subcase g1 == g2: impossible unless (mode!='monotone' or a1==a2) and
                #      v2 not ess in f|_{v1=a1} and v1 not ess in f|_{v2=a2} and f|_{v1=a1} == f|_{v2=a2};
                #      if possible, must provide eq_witness (a1 >= lb-2 or (1-a1,1-a2) >= lb-1).
                #   3. Subcase g1 != g2: witness kind in {AN (+3), NA (+3), NN (+2), AA (+4 with a1+3, a2+3)}.
                v1, a1 = int(args["v1"]), int(args["a1"])
                v2, a2 = int(args["v2"]), int(args["a2"])
                assert v1 != v2 and v1 in ev and v2 in ev and a1 in (0, 1) and a2 in (0, 1)
                fa1, fa1n = restrict_var(cnf, v1, a1), restrict_var(cnf, v1, 1 - a1)
                ga2, ga2n = restrict_var(cnf, v2, a2), restrict_var(cnf, v2, 1 - a2)
                assert not is_const(fa1) and not is_const(fa1n) and not is_const(ga2) and not is_const(ga2n)
                lb_f1_kill = match_child(fa1n, args["kill_v1"], verified)
                lb_f2_kill = match_child(ga2n, args["kill_v2"], verified)
                assert lb <= lb_f1_kill + 2 and lb <= lb_f2_kill + 2
                # Check g1 == g2 subcase
                eq_possible = ((mode != "monotone" or a1 == a2)
                               and (v2 not in ess_vars(fa1))
                               and (v1 not in ess_vars(ga2))
                               and (fa1 == ga2))
                if eq_possible:
                    ew = args["eq_witness"]
                    if ew["k"] == "A1":
                        assert lb <= match_child(fa1, ew["c"], verified) + 2
                    elif ew["k"] == "NN":
                        sub_nn = restrict_var(fa1n, v2, 1 - a2)
                        assert not is_const(sub_nn)
                        assert lb <= match_child(sub_nn, ew["c"], verified) + 1
                    else:
                        raise ValueError(f"Bad eq_witness kind: {ew['k']}")
                # Check g1 != g2 subcase
                nw = args["neq_witness"]
                nk = nw["k"]
                if nk == "AN":
                    sub = restrict_var(fa1, v2, 1 - a2)
                    assert not is_const(sub) and lb <= match_child(sub, nw["c"], verified) + 3
                elif nk == "NA":
                    sub = restrict_var(fa1n, v2, a2)
                    assert not is_const(sub) and lb <= match_child(sub, nw["c"], verified) + 3
                elif nk == "NN":
                    sub = restrict_var(fa1n, v2, 1 - a2)
                    assert not is_const(sub) and lb <= match_child(sub, nw["c"], verified) + 2
                elif nk == "AA":
                    sub = restrict_var(fa1, v2, a2)
                    assert not is_const(sub)
                    lb_aa = match_child(sub, nw["c_aa"], verified)
                    lb_a1 = match_child(fa1, nw["c_a1"], verified)
                    lb_a2 = match_child(ga2, nw["c_a2"], verified)
                    assert lb <= min(lb_aa + 4, lb_a1 + 3, lb_a2 + 3)
                else:
                    raise ValueError(f"Unknown F1_PAIR_CASCADE witness: {nk}")
            elif rule == "FIRST_GATE":
                assert nev >= 2
                r0 = {v: restrict_var(cnf, v, 0) for v in ev}
                r1 = {v: restrict_var(cnf, v, 1) for v in ev}
                ev0 = {v: set(ess_vars(r0[v])) for v in ev}
                ev1 = {v: set(ess_vars(r1[v])) for v in ev}
                cases_map = args["cases"]
                signs = [(0, 0), (1, 1)] if mode == "monotone" else [(0, 0), (0, 1), (1, 0), (1, 1)]
                for i in range(nev):
                    x = ev[i]
                    for j in range(i + 1, nev):
                        y = ev[j]
                        for a, b in signs:
                            total_first_gate_cases += 1
                            ckey = f"{x},{a},{y},{b}"
                            if ckey not in cases_map:
                                raise ValueError(f"Node {nid} missing first-gate case {ckey}")
                            w = cases_map[ckey]
                            fx_c = r0[x] if a == 0 else r1[x]
                            fy_c = r0[y] if b == 0 else r1[y]
                            fx_nc = r1[x] if a == 0 else r0[x]
                            fy_nc = r1[y] if b == 0 else r0[y]
                            dx = 2 if x in (ev0[y] if b == 0 else ev1[y]) else 1
                            dy = 2 if y in (ev0[x] if a == 0 else ev1[x]) else 1
                            kind = w["k"]
                            if kind == "CTRL_X":
                                assert not is_const(fx_c) and lb <= match_child(fx_c, w["c"], verified) + dx + 1
                            elif kind == "CTRL_Y":
                                assert not is_const(fy_c) and lb <= match_child(fy_c, w["c"], verified) + dy + 1
                            elif kind == "NCTRL_X":
                                assert dx == 2 and not is_const(fx_nc) and lb <= match_child(fx_nc, w["c"], verified) + 2
                            elif kind == "NCTRL_Y":
                                assert dy == 2 and not is_const(fy_nc) and lb <= match_child(fy_nc, w["c"], verified) + 2
                            elif kind == "SPLIT_POL_X":
                                assert dx == 2 and not is_const(fx_c) and not is_const(fx_nc)
                                assert lb <= min(match_child(fx_c, w["c1"], verified) + 4, match_child(fx_nc, w["c2"], verified) + 3)
                            elif kind == "SPLIT_POL_Y":
                                assert dy == 2 and not is_const(fy_c) and not is_const(fy_nc)
                                assert lb <= min(match_child(fy_c, w["c1"], verified) + 4, match_child(fy_nc, w["c2"], verified) + 3)
                            elif kind == "PAIR_XY":
                                cval, dval = int(w["cx"]), int(w["cy"])
                                assert cval in (0, 1) and dval in (0, 1)
                                sub_xy = restrict_var(r0[x] if cval == 0 else r1[x], y, dval)
                                assert not is_const(sub_xy) and lb <= match_child(sub_xy, w["c"], verified) + dx + dy
                            elif kind == "SAME_POL_5":
                                assert dx == 2 and dy == 2 and not is_const(fx_nc) and not is_const(fy_nc)
                                lb_xnc = match_child(fx_nc, w["x_nc"], verified)
                                lb_ync = match_child(fy_nc, w["y_nc"], verified)
                                side = w.get("side", "ab")
                                sub_mix = restrict_var(fx_c, y, 1 - b) if side == "ab" else restrict_var(fx_nc, y, b)
                                assert not is_const(sub_mix)
                                lb_mix = match_child(sub_mix, w["mix"], verified)
                                assert lb <= min(lb_xnc + 3, lb_ync + 3, lb_mix + 5)
                            elif kind == "MON_DICHOT_5":
                                assert mode == "monotone" and a == b and dx == 2 and dy == 2
                                assert not is_const(fx_nc) and not is_const(fy_nc)
                                lb_xnc = match_child(fx_nc, w["x_nc"], verified)
                                lb_ync = match_child(fy_nc, w["y_nc"], verified)
                                if w.get("ctrl_side", "x") == "x":
                                    assert not is_const(fx_c)
                                    lb_c = match_child(fx_c, w["ctrl"], verified)
                                else:
                                    assert not is_const(fy_c)
                                    lb_c = match_child(fy_c, w["ctrl"], verified)
                                sub_nc_nc = restrict_var(fx_nc, y, 1 - b)
                                assert not is_const(sub_nc_nc)
                                lb_nc2 = match_child(sub_nc_nc, w["nc_nc"], verified)
                                assert lb <= min(lb_xnc + 3, lb_ync + 3, lb_c + 5, lb_nc2 + 5)
                            else:
                                raise ValueError(f"Unknown first-gate witness kind: {kind}")
            else:
                raise ValueError(f"Unknown rule: {rule}")

            verified[nid] = (cnf, lb)

        root_id = int(header["root_id"])
        assert root_id in verified
        rcnf, rlb = verified[root_id]
        assert rcnf == expected_root_cnf and rlb >= expected_target
        print(f"VERIFIED OK [{mode}]: {header.get('name', path)} -> LB >= {rlb}")
        print(f"  Declarations: {len(verified)}, First-gate cases checked: {total_first_gate_cases}")
        print(f"  Rules: {rule_counts}")


if __name__ == "__main__":
    verify_file(sys.argv[1])
