> [!IMPORTANT]
> **Consolidated Repository Notice:** This repository has been consolidated into **[`bcdennis/protected-graph-circuit-complexity`](https://github.com/bcdennis/protected-graph-circuit-complexity)** (under [`prior_tracks/r34-circuit-bounds/`](https://github.com/bcdennis/protected-graph-circuit-complexity/tree/main/prior_tracks/r34-circuit-bounds)).
>
> **Upgrades in the consolidated repo:** Pure Lean 4.36.0 machine-checked proofs (`0 sorry`, `0 native_decide`) of all-$k$ Kupitz ladders, exact bare **$B(\mathrm{COVER}(Q_3)) = 19$** (upgrading `>= 18`), all 256 partial 3-cubes, universal matching UBs, and 11+ protected polyhedra. See **[`LEAN_VERIFICATION_STATUS.md`](https://github.com/bcdennis/protected-graph-circuit-complexity/blob/main/LEAN_VERIFICATION_STATUS.md)** for the complete Lean vs. non-Lean status matrix.

---

# R34 Boolean Circuit Lower Bounds & Structural Theorems

Zero-dependency machine-checked certificates, standalone Python verifiers, and self-contained proofs addressing Colin N. Kupitz's **R34** Boolean circuit complexity problems over the binary basis $U_2 = \{\mathrm{AND}, \mathrm{OR}, \mathrm{NOT}\}$ (unit gate cost, unrestricted fan-out, constants free; cf. [kupitzc.github.io](https://kupitzc.github.io/blog/index.html#take-matrix) and [Zenodo 25167495](https://zenodo.org/records/25167495)).

## Quick Verification (< 10 seconds, Python 3 stdlib only)

```bash
./verify_all.sh
```

This runs all 8 bundled zero-dependency Python verification scripts (certificates + exhaustive small-circuit & DAG soundness audits) with exit code `0`.

## Summary of Verified Results

| Problem / Theorem | Prior Published | Verified Here | Directory / Certificate |
|---|---|---|---|
| **Canonical 4-var 3-SAT** $C(S_4) = C(\neg\mathrm{COVER}(Q_4))$ | $45 \le C(S_4) \le 56$ | **$50 \le C(S_4) \le 56$** (+5 gates; gap $11 \to 6$) | [`s4-lower-bound/`](s4-lower-bound/) ($B \ge 48$, $B_{\mathrm{mon}} \ge 49$) |
| **Universal Rung-Extension Theorem** | Machine-checked doubling for $k=7$ | **Universal for ALL $k \ge 1$ & ALL graphs $G$** (6-line proof, zero `FIRST_GATE`) | [`universal-rung-extension/universal_theorem_u.jsonl`](universal-rung-extension/universal_theorem_u.jsonl) (10 nodes) |
| **Matching UB & Double-Pendant Parity Dichotomy** | Empirical $D_{\mathrm{same}}(7)=50$ | **Proved** $B_{\mathrm{mon}}(f_G) \le \sum d_u - 1 - \nu(G)$ & exact even/odd rail flip ($D_{\mathrm{same}}(2m) \le 14m$, $D_{\mathrm{opp}}(2m+1) \le 14m+7$) | [`matching-ub-parity/verify_matching_ub.py`](matching-ub-parity/verify_matching_ub.py) (exhaustive $2^n$ truth tables) |
| **Unconditional Fanout-1 Pair Cascade** ($r=2,3$) & $\mathrm{COVER}(Q_3)$ | Baseline local gate elimination: $17$ | **$B(\mathrm{COVER}(Q_3)) \ge 18$ & $B_{\mathrm{mon}} \ge 18$** (1 below $\mathrm{UB}_{\mathrm{match}}=19$) | [`fanout1-cascade-q3/q3_fc_18.jsonl`](fanout1-cascade-q3/q3_fc_18.jsonl) (286 decls) & [`q3_mon_18.jsonl`](fanout1-cascade-q3/q3_mon_18.jsonl) (277 decls) |
| **2×3 Ladder Cover** $F_3$ (Zenodo 25167495) | $16$ (312 signed first-gate cases) | **$16$** compressed to **211 declarations** (only 6 `FIRST_GATE` nodes) | [`fanout1-cascade-q3/f3_fc_16.jsonl`](fanout1-cascade-q3/f3_fc_16.jsonl) |

See **[REPORT.md](REPORT.md)** for full self-contained proofs of all theorems and lemmas, 71-graph tightness classification, Depth-4 $Q_4$ obstruction analysis, SHA-256 digests, and audit trail.

## Reproducing the Full $50 \le C(S_4) \le 56$ Certificates

The two pre-generated `S_4` certificate files (`cert_s4_fc48.jsonl` and `cert_s4_mon49.jsonl`, ~253 MB each) exceed GitHub's 100 MB file limit, so the repository ships the deterministic C++20 generator and standalone Python verifier in [`s4-lower-bound/`](s4-lower-bound/). Regenerating and verifying both certificates takes ~13 seconds on a 32-core CPU (or ~1–3 minutes on a laptop):

```bash
cd s4-lower-bound
g++ -O3 -std=c++20 -fopenmp gen_s4_50_cert.cpp -o gen_s4_50_cert
./gen_s4_50_cert
python3 verify_cert.py cert_s4_fc48.jsonl
python3 verify_cert.py cert_s4_mon49.jsonl
```

Expected verified output:
- `cert_s4_fc48.jsonl`: `211,640` declarations, `1,341,372` signed first-gate cases → `B(COVER(Q_4)) >= 48`
- `cert_s4_mon49.jsonl`: `211,640` declarations, `670,686` monotone first-gate cases → `B_mon(COVER(Q_4)) >= 49`
- Combined counted-NOT bound: `C(S_4) >= min(49 + 1, 48 + 2) = 50`.

## Repository Layout

- [`universal-rung-extension/`](universal-rung-extension/) — 6-line Universal Rung-Extension Theorem (10-node JSONL certificate, zero-dependency Python verifier, C++ emitter, and hostile-audit falsification tests).
- [`matching-ub-parity/`](matching-ub-parity/) — Exhaustive $2^n$ monotone circuit verifiers for $D_{\mathrm{same}}(2)=14$, $D_{\mathrm{opp}}(3)=21$, and $C_4$ gadgets; exact $C_4$ gadget DFS; 71-graph structural tightness dataset (`graph_features.json`).
- [`fanout1-cascade-q3/`](fanout1-cascade-q3/) — Unconditional Fanout-1 Pair/Triple Cascade soundness tests (468 FC3 pairs, 516 MON4 pairs, 22,668 non-redundant DAGs), `verify_cert_v2.py`, and verified JSONL certificates for `COVER(Q_3) >= 18` (FC & MON) and `COVER(F_3) >= 16`.
- [`s4-lower-bound/`](s4-lower-bound/) — `50 <= C(S_4) <= 56` certificate generator (`gen_s4_50_cert.cpp`), zero-dependency verifier (`verify_cert.py`), exhaustive small-circuit lemma test (`test_lemmas_exhaustive.py`), Depth-4 `Aut(Q_4)` obstruction diagnostics (`push_s4_51.cpp`, `diag_s4_51.cpp`, `check_mon_q4_50.cpp`), and non-exhaustive UB healing search (`ub_q4_heal.cpp`).

## Honest Open Gaps & Disclosure

- **Open problems remaining:** `C(S_4) >= 51`, the all-$k$ ladder pendant conjecture `P(k) = S(k) + 3`, `S(10) = 65` via opposite-rail `D_opp(8) = 57`, and the exact value of `COVER(Q_3)` (`18` vs `19`).
- **Scope & review:** All bounds are finite circuit bounds and do not bridge the asymptotic barrier to $\mathsf{P} \neq \mathsf{NP}$. Independent human mathematical review of the lemmas and verifiers has not yet been performed.
- **AI contribution disclosure:** Proofs, C++ solvers/emitters, and Python verifiers were developed with AI assistance (Antigravity + Janus 3.2/3.3 appraisal/audit tooling) and checked via standalone deterministic verification scripts.

## License

Apache License 2.0 — see [LICENSE](LICENSE).
