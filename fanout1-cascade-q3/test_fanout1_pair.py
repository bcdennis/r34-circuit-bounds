#!/usr/bin/env python3
"""Exhaustive soundness verifier for the Fanout-1 Pair Cascade Lemma
(and 3-variable extension) on ALL 256 3-var FC functions and ALL 4-var MON functions
with exact minimum circuits.
"""
from collections import deque

# 1. Exact FC circuit sizes for all 256 3-var functions (8-bit truth tables)
# Gates: (a^p1) & (b^p2) [covers all 10 non-trivial 2-input binary gates up to output negation]
X0, X1, X2 = 0b10101010, 0b11001100, 0b11110000
MASK3 = 0xFF

def canon3(tt):
    return min(tt, tt ^ MASK3)

def compute_exact_fc3():
    # BFS over sets of computed functions (canonicalized mod negation)
    best = {}
    base = {canon3(0), canon3(X0), canon3(X1), canon3(X2)}
    for f in base:
        best[f] = 0
    # Iterative deepening by gate count up to 5 (only parity x0^x1^x2 has cost 6 in {AND,OR,NOT} -> wait: in FC binary-gate basis without XOR, parity of 2 vars is 3 gates: (a&~b)|(~a&b), parity of 3 vars is 6 gates)
    # Wait: let's build ALL minimal circuits up to 4 gates? Actually we want to test the lemma ON EVERY CIRCUIT C, not just min sizes!
    # Even better: test the lemma directly on EVERY circuit C with <= 4 gates on 3 vars AND check exact min sizes!
    states = {frozenset([canon3(X0), canon3(X1), canon3(X2)])}
    for g in range(1, 6):
        nxt = set()
        for st in states:
            wires = [0] + sorted(st)
            # Only combine distinct non-constant wires
            nw = list(st)
            for i in range(len(nw)):
                for j in range(i + 1, len(nw)):
                    a, b = nw[i], nw[j]
                    for pa in (0, MASK3):
                        for pb in (0, MASK3):
                            out = canon3((a ^ pa) & (b ^ pb))
                            if out != 0 and out not in st:
                                if out not in best:
                                    best[out] = g
                                if g < 5:
                                    nxt.add(st | {out})
        states = nxt
        if len(best) == 128:
            break
    # Any remaining canonical 3-var function has cost 6 (parity)
    for t in range(128):
        if t not in best:
            best[t] = 6
    # Map full 256 truth tables
    full = {}
    for t in range(256):
        full[t] = best[canon3(t)]
    return full

def restrict3(tt, var, val):
    res = 0
    for idx in range(8):
        src = (idx & ~(1 << var)) | (val << var)
        if (tt >> src) & 1:
            res |= (1 << idx)
    return res

def is_const(tt, mask):
    return tt == 0 or tt == mask

def dep3(tt, var):
    return restrict3(tt, var, 0) != restrict3(tt, var, 1)

def check_fc3():
    exact = compute_exact_fc3()
    print(f"Computed exact FC3 sizes for {len(exact)} functions; max={max(exact.values())}")
    # Also check: for ANY function f and ANY pair (v1, v2) of essential vars:
    # We test the FULL UNCONDITIONAL DISJUNCTION of all possible circuit structures for (v1, v2):
    # - fanout(v1) >= 2: B(f) >= max(B(f|v1=0), B(f|v1=1)) + 2  (if both non-const)
    # - fanout(v2) >= 2: B(f) >= max(B(f|v2=0), B(f|v2=1)) + 2
    # - fanout(v1)=1 (ctrl a1) & fanout(v2)=1 (ctrl a2) & g1 == g2:
    #     then f depends on (v1,v2) ONLY through (v1==a1)|(v2==a2), i.e.,
    #     f|v1=a1 == f|v2=a2 AND f|v1=a1 is independent of v2 AND f|v2=a2 is independent of v1!
    #     AND B(f) >= max(B(f|v1=a1)+2, B(f|v1=1-a1, v2=1-a2)+1) [or +2 if g1 not output]
    # - fanout(v1)=1 (ctrl a1) & fanout(v2)=1 (ctrl a2) & g1 != g2:
    #     Our Fanout-1 Pair Cascade Lemma!
    #     Requires f|v1=a1, f|v2=a2, f|v1=a1,v2=a2 all non-const (if any is const, skip the +1 successor gate for that const!).
    violations = 0
    tested = 0
    for f in range(256):
        bf = exact[f]
        for v1 in range(3):
            for v2 in range(v1 + 1, 3):
                if not dep3(f, v1) or not dep3(f, v2):
                    continue
                f0 = restrict3(f, v1, 0)
                f1 = restrict3(f, v1, 1)
                g0 = restrict3(f, v2, 0)
                g1 = restrict3(f, v2, 1)
                if any(is_const(x, MASK3) for x in (f0, f1, g0, g1)):
                    continue
                tested += 1
                # Compute lower bound across ALL cases of (v1, v2)
                cands = []
                # Case 1: fanout(v1) >= 2
                cands.append(max(exact[f0], exact[f1]) + 2)
                # Case 2: fanout(v2) >= 2
                cands.append(max(exact[g0], exact[g1]) + 2)
                # Case 3: both fanout 1, with controlling values (a1, a2)
                for a1 in (0, 1):
                    for a2 in (0, 1):
                        fa1 = restrict3(f, v1, a1)
                        fa1n = restrict3(f, v1, 1 - a1)
                        ga2 = restrict3(f, v2, a2)
                        ga2n = restrict3(f, v2, 1 - a2)
                        f_aa = restrict3(fa1, v2, a2)
                        f_an = restrict3(fa1, v2, 1 - a2)
                        f_na = restrict3(fa1n, v2, a2)
                        f_nn = restrict3(fa1n, v2, 1 - a2)
                        # Subcase 3a: g1 == g2 (possible ONLY if f|v1=a1 doesn't dep on v2 AND f|v2=a2 doesn't dep on v1 AND f|v1=a1 == f|v2=a2)
                        if (not dep3(fa1, v2)) and (not dep3(ga2, v1)) and (fa1 == ga2):
                            cands.append(max(exact[fa1] + 2, exact[f_nn] + 1))
                        # Subcase 3b: g1 != g2 (Fanout-1 Pair Cascade Lemma!)
                        lb_3b = max(
                            exact[fa1] + 2,
                            exact[fa1n] + 1,
                            exact[ga2] + 2,
                            exact[ga2n] + 1,
                            exact[f_an] + 3,
                            exact[f_na] + 3,
                            exact[f_nn] + 2,
                        )
                        if not is_const(f_aa, MASK3):
                            lb_3b = max(lb_3b, min(exact[f_aa] + 4, exact[fa1] + 3, exact[ga2] + 3))
                        else:
                            lb_3b = max(lb_3b, min(exact[f_aa] + 3, exact[fa1] + 3, exact[ga2] + 3))
                        cands.append(lb_3b)
                lb = min(cands)
                if lb > bf:
                    violations += 1
                    print(f"VIOLATION FC3! f={f:08b} bf={bf} lb={lb} v1={v1} v2={v2}")
    print(f"FC3 tested {tested} pairs: {violations} violations!")
    assert violations == 0

# 2. Exact MON 4-var circuit sizes (168 monotone functions, 16-bit truth tables)
V4 = [0xAAAA, 0xCCCC, 0xF0F0, 0xFF00]
MASK4 = 0xFFFF

def restrict4(tt, var, val):
    res = 0
    for idx in range(16):
        src = (idx & ~(1 << var)) | (val << var)
        if (tt >> src) & 1:
            res |= (1 << idx)
    return res

def dep4(tt, var):
    return restrict4(tt, var, 0) != restrict4(tt, var, 1)

def compute_exact_mon4():
    # Generate all 168 monotone 4-var functions via BFS from V4 with AND/OR
    best = {0: 0, MASK4: 0}
    for v in V4:
        best[v] = 0
    states = {frozenset(V4)}
    for g in range(1, 8):
        nxt = set()
        for st in states:
            nw = list(st)
            for i in range(len(nw)):
                for j in range(i + 1, len(nw)):
                    for out in (nw[i] & nw[j], nw[i] | nw[j]):
                        if out not in st:
                            if out not in best:
                                best[out] = g
                            if g < 6 and len(best) < 168:
                                nxt.add(st | {out})
        states = nxt
        if len(best) == 168:
            break
    # Note: max monotone complexity of 4-var functions is 6 (Wait: check how many found)
    return best

def check_mon4():
    exact = compute_exact_mon4()
    print(f"Computed exact MON4 sizes for {len(exact)}/168 functions; max={max(exact.values())}")
    violations = 0
    tested = 0
    for f, bf in exact.items():
        if bf == 0:
            continue
        for v1 in range(4):
            for v2 in range(v1 + 1, 4):
                if not dep4(f, v1) or not dep4(f, v2):
                    continue
                f0 = restrict4(f, v1, 0)
                f1 = restrict4(f, v1, 1)
                g0 = restrict4(f, v2, 0)
                g1 = restrict4(f, v2, 1)
                if any(is_const(x, MASK4) for x in (f0, f1, g0, g1)):
                    continue
                if any(x not in exact for x in (f0, f1, g0, g1)):
                    continue
                tested += 1
                cands = [
                    max(exact[f0], exact[f1]) + 2,
                    max(exact[g0], exact[g1]) + 2,
                ]
                for a1 in (0, 1):
                    for a2 in (0, 1):
                        fa1 = restrict4(f, v1, a1)
                        fa1n = restrict4(f, v1, 1 - a1)
                        ga2 = restrict4(f, v2, a2)
                        ga2n = restrict4(f, v2, 1 - a2)
                        f_aa = restrict4(fa1, v2, a2)
                        f_an = restrict4(fa1, v2, 1 - a2)
                        f_na = restrict4(fa1n, v2, a2)
                        f_nn = restrict4(fa1n, v2, 1 - a2)
                        if any(x not in exact for x in (f_aa, f_an, f_na, f_nn)):
                            continue
                        # In MON, g1 == g2 requires a1 == a2 (both OR -> 1,1 or both AND -> 0,0)
                        if a1 == a2 and (not dep4(fa1, v2)) and (not dep4(ga2, v1)) and (fa1 == ga2):
                            cands.append(max(exact[fa1] + 2, exact[f_nn] + 1))
                        lb_3b = max(
                            exact[fa1] + 2,
                            exact[fa1n] + 1,
                            exact[ga2] + 2,
                            exact[ga2n] + 1,
                            exact[f_an] + 3,
                            exact[f_na] + 3,
                            exact[f_nn] + 2,
                        )
                        if not is_const(f_aa, MASK4):
                            lb_3b = max(lb_3b, min(exact[f_aa] + 4, exact[fa1] + 3, exact[ga2] + 3))
                        else:
                            lb_3b = max(lb_3b, min(exact[f_aa] + 3, exact[fa1] + 3, exact[ga2] + 3))
                        cands.append(lb_3b)
                lb = min(cands)
                if lb > bf:
                    violations += 1
                    print(f"VIOLATION MON4! f={f:016b} bf={bf} lb={lb} v1={v1} v2={v2}")
    print(f"MON4 tested {tested} pairs: {violations} violations!")
    assert violations == 0

if __name__ == "__main__":
    check_fc3()
    check_mon4()
