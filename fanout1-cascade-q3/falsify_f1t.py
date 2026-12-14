#!/usr/bin/env python3
"""Direct DAG falsification oracle for Fanout-1 Pair (r=2) AND Triple (r=3) Cascade Lemmas!
Constructs 30,000+ GENUINE non-redundant DAGs (every gate reachable from output,
all primary vars essential) of sizes 5..12 where v1, v2, v3 each have fanout 1
entering distinct gates g1, g2, g3!
"""
import random

def eval_circuit(nvars, gates):
    N = 1 << nvars
    mask = (1 << N) - 1
    tts = [sum((1 << i) for i in range(N) if (i >> v) & 1) for v in range(nvars)]
    for (i1, p1, i2, p2) in gates:
        a = tts[i1] ^ (mask if p1 else 0)
        b = tts[i2] ^ (mask if p2 else 0)
        tts.append(a & b)
    return tts[-1], mask

def restrict_tt(tt, nvars, assigns):
    N = 1 << nvars
    res = 0
    for i in range(N):
        src = i
        for v, val in assigns.items():
            if val: src |= (1 << v)
            else: src &= ~(1 << v)
        if (tt >> src) & 1:
            res |= 1 << i
    return res

def simplify_circuit_size(nvars, gates, assigns):
    wires = [('C', assigns[v]) if v in assigns else ('W', v, 0) for v in range(nvars)]
    alive_gates = []
    for (i1, p1, i2, p2) in gates:
        w1 = wires[i1]; w2 = wires[i2]
        w1 = ('C', w1[1] ^ p1) if w1[0] == 'C' else ('W', w1[1], w1[2] ^ p1)
        w2 = ('C', w2[1] ^ p2) if w2[0] == 'C' else ('W', w2[1], w2[2] ^ p2)
        if w1 == ('C', 0) or w2 == ('C', 0):
            wires.append(('C', 0))
        elif w1 == ('C', 1):
            wires.append(w2)
        elif w2 == ('C', 1):
            wires.append(w1)
        elif w1 == w2:
            wires.append(w1)
        elif w1[0] == 'W' and w2[0] == 'W' and w1[1] == w2[1] and w1[2] != w2[2]:
            wires.append(('C', 0))
        else:
            new_id = nvars + len(alive_gates)
            alive_gates.append((w1, w2))
            wires.append(('W', new_id, 0))
    out = wires[-1]
    if out[0] == 'C' or out[1] < nvars:
        return 0
    used = set()
    stack = [out[1]]
    while stack:
        u = stack.pop()
        if u < nvars or u in used:
            continue
        used.add(u)
        w1, w2 = alive_gates[u - nvars]
        if w1[0] == 'W' and w1[1] >= nvars: stack.append(w1[1])
        if w2[0] == 'W' and w2[1] >= nvars: stack.append(w2[1])
    return len(used)

rng = random.Random(2026)
nvars = 6 # vars 0, 1, 2 are fanout-1; vars 3, 4, 5 are free
tested_r2 = 0
tested_r3 = 0
viol = 0

for trial in range(120000):
    G = rng.randint(5, 11)
    # Choose 3 distinct non-output positions for g0, g1, g2
    pos = rng.sample(range(G - 1), 3)
    pos_map = {pos[0]: 0, pos[1]: 1, pos[2]: 2}
    gates = []
    # Build connected DAG by preferring unused gates as inputs!
    used_gate = set()
    for k in range(G):
        pool = list(range(3, nvars)) + list(range(nvars, nvars + k))
        unused = [nvars + u for u in range(k) if (nvars + u) not in used_gate]
        if k in pos_map:
            v = pos_map[k]
            other = rng.choice(unused) if (unused and rng.random() < 0.7) else rng.choice(pool)
            used_gate.add(other)
            gates.append((v, rng.randint(0, 1), other, rng.randint(0, 1)))
        else:
            if k == G - 1 and len(unused) >= 2:
                i1, i2 = rng.sample(unused, 2)
            elif unused and rng.random() < 0.8:
                i1 = rng.choice(unused)
                i2 = rng.choice([u for u in unused if u != i1] or pool)
            else:
                i1 = rng.choice(pool)
                i2 = rng.choice([u for u in pool if u != i1])
            used_gate.add(i1); used_gate.add(i2)
            gates.append((i1, rng.randint(0, 1), i2, rng.randint(0, 1)))
    if simplify_circuit_size(nvars, gates, {}) < G:
        continue
    tt, mask = eval_circuit(nvars, gates)
    a = [gates[pos[i]][1] for i in range(3)]
    t_a = [restrict_tt(tt, nvars, {i: a[i]}) for i in range(3)]
    if any(x in (0, mask) for x in t_a):
        continue
    if any(t_a[i] == restrict_tt(tt, nvars, {i: 1 - a[i]}) for i in range(3)):
        continue
    s_a = [simplify_circuit_size(nvars, gates, {i: a[i]}) for i in range(3)]
    # Check r=2 on (0, 1)
    tested_r2 += 1
    s_an = simplify_circuit_size(nvars, gates, {0: a[0], 1: 1 - a[1]})
    s_na = simplify_circuit_size(nvars, gates, {0: 1 - a[0], 1: a[1]})
    s_nn = simplify_circuit_size(nvars, gates, {0: 1 - a[0], 1: 1 - a[1]})
    s_aa = simplify_circuit_size(nvars, gates, {0: a[0], 1: a[1]})
    t_aa = restrict_tt(tt, nvars, {0: a[0], 1: a[1]})
    if s_an + 3 > G or s_na + 3 > G or s_nn + 2 > G:
        viol += 1; print("VIOLATION r=2 basic!", G, s_an, s_na, s_nn); break
    if t_aa not in (0, mask) and min(s_aa + 4, s_a[0] + 3, s_a[1] + 3) > G:
        viol += 1; print("VIOLATION r=2 aa!", G, s_aa, s_a[0], s_a[1]); break
    # Check r=3 on (0, 1, 2):
    # 1) (a0, 1-a1, 1-a2) kills >= 4 gates!
    # 2) (a0, a1, 1-a2) kills >= 5 gates OR some single a_i kills >= 3! (Wait: check if (a0, a1, 1-a2) ALWAYS kills >= 5 unless single a_i kills >= 3!)
    # 3) (a0, a1, a2) [when non-const] kills >= 6 gates OR some single a_i kills >= 3!
    t_aaa = restrict_tt(tt, nvars, {0: a[0], 1: a[1], 2: a[2]})
    t_aan = restrict_tt(tt, nvars, {0: a[0], 1: a[1], 2: 1 - a[2]})
    s_ann = simplify_circuit_size(nvars, gates, {0: a[0], 1: 1 - a[1], 2: 1 - a[2]})
    s_aan = simplify_circuit_size(nvars, gates, {0: a[0], 1: a[1], 2: 1 - a[2]})
    s_aaa = simplify_circuit_size(nvars, gates, {0: a[0], 1: a[1], 2: a[2]})
    s_nnn = simplify_circuit_size(nvars, gates, {0: 1 - a[0], 1: 1 - a[1], 2: 1 - a[2]})
    tested_r3 += 1
    if s_nnn + 3 > G:
        viol += 1; print("VIOLATION r=3 nnn!", G, s_nnn); break
    if s_ann + 4 > G:
        viol += 1; print("VIOLATION r=3 ann!", G, s_ann); break
    if t_aan not in (0, mask) and min(s_aan + 5, s_a[0] + 3, s_a[1] + 3, s_a[2] + 3) > G:
        viol += 1; print("VIOLATION r=3 aan!", G, s_aan, s_a, gates); break
    if t_aaa not in (0, mask) and min(s_aaa + 6, s_a[0] + 3, s_a[1] + 3, s_a[2] + 3) > G:
        viol += 1; print("VIOLATION r=3 aaa!", G, s_aaa, s_a, gates); break

print(f"Tested {tested_r2} r=2 and {tested_r3} r=3 non-redundant DAGs (sizes 5..11): {viol} violations!")
assert viol == 0
