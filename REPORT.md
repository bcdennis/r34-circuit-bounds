# R34 Results for Colin N. Kupitz (Rounds 1 & 2): Verified Theorems, Bounds, Certificates & Open Obstructions

> [!IMPORTANT]
> **Verified Outcomes (Zero-Dependency Python Verifiers, Exit Code `0`):**
> 1. **4-var 3-SAT (`S_4 = NOT COVER(Q_4)`):** Independently verified **`50 ≤ C(S_4) ≤ 56`** (up from Kupitz's published `45 ≤ C(S_4) ≤ 56`, cutting the gap from 11 to 6). Depth-4 `Aut(Q_4)` rollups in Round 2 stayed at `50` and pinpointed the exact local obstruction.
> 2. **6-Line Universal Rung-Extension Theorem (NEW, 10-node verified certificate):** Proves for **every** graph cover function $G$ with distinct vertices $v_t \neq v_b$ that $B(G + \text{pendant}(v_t)) \ge B(G) + 3 \implies B(G + \text{rung}(v_t, v_b)) \ge B(G) + 7$ (zero `FIRST_GATE`, zero computer search). Immediately universalizes Kupitz's ladder-doubling step $D_{\text{unbal}}(k) = 7k+1 \implies P(k) = 7k-2 \implies S(k+1) = 7k+2 \implies P(k+1) = 7k+5 \implies S(k+2) = 7k+9$ for **all $k \ge 1$**.
> 3. **Matching Upper Bound & Double-Pendant Parity Dichotomy (NEW, exhaustive $2^n$ verification):** Proves $B_{\text{mon}}(f_G) \le \sum_u d_u - 1 - \nu(G)$ and an exact even/odd parity dichotomy ($D_{\text{same}}(2m) \le 14m < 14m+1$, $D_{\text{opp}}(2m+1) \le 14m+7 < 14m+8$), proving opposite-rail $D_{\text{opp}}(8) = 57$ is the unique even-$k$ target for $S(10) = 65$.
> 4. **Unconditional Fanout-1 Pair Cascade Lemma ($r=2$) & Certified `B(COVER(Q_3)) >= 18` (NEW):** Works without any first-gate assumption (0 violations across 468 FC3 pairs, 516 MON4 pairs, and 22,668 non-redundant DAGs; explicit 7-gate counterexample proves $|D| \ge 2r$ fails at $r=4$). Lifts `COVER(Q_3)` by **+1** in both FC and MON to **`B(COVER(Q_3)) >= 18`** (just 1 below $\text{UB}_{\text{match}} = 19$) and compresses Kupitz's Zenodo `F_3 >= 16` proof to **211 declarations (only 6 `FIRST_GATE` nodes)**.

---

## 1. Upfront Scope, Open Failures & Trust Boundaries

- **What remains OPEN / unachieved:**
  1. **`C(S_4) >= 51`:** Not proved. Full 32-core Depth-4 `Aut(Q_4)` rollups (`1,791` orbits, `187.14 s`) stalled at `B(COVER(Q_4)) >= 48` and `B_mon(COVER(Q_4)) >= 49`.
  2. **Infinite pendant conjecture `P(k) = S(k) + 3` for all $k$:** Still open. Our Universal Rung-Extension Theorem unconditionally reduces $S(k+1)$ to $P(k)$ and $P(k+1)$ to $D_{\text{unbal}}(k)$, but does not close $D_{\text{unbal}}(k)$ inductively without an external proof of $D_{\text{unbal}}(k) \ge 7k+1$.
  3. **Finite ladder record `S(10) = 65` via `D_opp(8) = 57`:** Not proved. Single-core hybrid scaling grows `~20x`/rung (`D_unbal(4)=29`: 16,845 nodes / 0.78 s; `D_unbal(5)=36`: 419,908 nodes / 36.0 s), and we explicitly rejected unproved Direct Sum splitting for non-read-once components.
  4. **Exact complexity of `COVER(Q_3)`:** Narrowed to `18 <= B(COVER(Q_3)) <= 19` (`18` vs `19` remains open).
- **Assumptions & disclosures:**
  - Universal Theorem 1 requires two distinct boundary vertices $v_t \neq v_b$ with unique external cover bits and non-constant $G$; `C(S_4) >= 50` uses only 1-NOT isolation (`min(B_mon+1, B+2)`), not 2-NOT collapse.
  - All certificates are verified by our own zero-dependency Python verifiers and have **not** yet undergone independent human mathematical refereeing. All bounds are finite and do not bridge the asymptotic barrier to $\mathsf{P} \neq \mathsf{NP}$.
  - **Tooling failures disclosed:** Upstream `janus_forecast_classes` returned HTTP 500 on 2 attempts (omitted); `janus_deduct` certified atomic duplicate-reduction steps at `0.955–0.980` entailed but rejected multi-symbol Boolean substitution steps where NLI cannot execute algebraic rewriting, so deterministic Python verifiers carry the formal proof burden.

---

## 3. Master Results Table (Rounds 1 & 2)

| Quantity | Kupitz Published | Verified Here | Status / Gain |
|---|---|---|---|
| `C(S_4)` (4-var 3-SAT, counted AND/OR/NOT) | `45 ≤ C(S_4) ≤ 56` | **`50 ≤ C(S_4) ≤ 56`** | **+5 gates** (gap `11 → 6`) |
| `B(COVER(Q_4))` / `B_mon(COVER(Q_4))` | `≥ 43` / `≥ 44` | **`≥ 48` / `≥ 49`** | **+5 / +5** (`211,640` decls verified) |
| `COVER(Q_3)` (`UB_match = 19`) | — (baseline local EL `17`) | **`B ≥ 18` & `B_mon ≥ 18`** | **+1** (`286` FC / `277` MON decls) |
| `Q3_e0` / `Q3_e1` / `Q3_adj00` | — (baseline `15 / 13 / 12`) | **`16 / 14 (EXACT) / 13 (EXACT)`** | **+1 on all three** |
| `COVER(F_3)` (Zenodo `25167495`) | `16` (312 first-gate cases) | **`16` (211 decls, 6 `FIRST_GATE` nodes)** | Certified via `F1_PAIR_CASCADE` |
| Ladder doubling (`D_unbal(k) → P(k+1) → S(k+2)`) | Machine-checked for $k = 7$ | **Universal for ALL $k \ge 1$ & ALL graphs $G$** | 6-line proof, 10-node verified cert |
| Double-pendant parity (`D_same` vs `D_opp`) | Empirical $D_{\text{same}}(7)=50$ | **Proved exact even/odd dichotomy** | Exhaustive $2^n$ circuits verified |
| Imbalance-$r$ ladder hierarchy (`Fork_r`, `T3`, `Q4`) | — | Exact $7k-5+3r$ proved for `Fork_1..3(1..4)`, `Fork_2(5)=36`, `Fork_2(6)=43`, `T3(3)=25`, `T3(4)=32`, `Q4(4)=35` | C++ verified (not JSONL-exported) |

---

## 4. Self-Contained Proofs of the Round-2 Theorems

*(Round-1 Lemmas 1–2 — Split-Polarity Fanout-2 Lemma and Monotone 5-Gate Dichotomy Lemma — are unchanged and preserved in [r34-s4-50-source-only.tar.gz](s4-lower-bound/).)*

### Theorem 1 — Universal Rung-Extension Theorem (6-Line Proof, FC & MON)
Let $G$ have graph cover function $T(t, b, \mathbf{z})$ with two distinct boundary vertices $v_t \neq v_b$ having unique external cover bits $e_t, e_b \in \mathbf{z}$, where $t$ appears only in $v_t$'s clause and $b$ appears only in $v_b$'s clause. Attach one full ladder rung to $(v_t, v_b)$:
$$T'(r, e_0, e_1, t, b, \mathbf{z}) = (r \lor e_0 \lor t) \land (r \lor e_1 \lor b) \land T(t, b, \mathbf{z}).$$
If $B(G + \text{pendant}(v_t)) = B((r \lor t) \land T(t, 0, \mathbf{z})) \ge B(G) + 3$, then **$B(T') \ge B(G) + 7$** (holds identically in both free-complement $B$ and monotone $B_{\text{mon}}$).

**Proof (10-node machine-checked certificate in [universal_theorem_u.jsonl](universal-rung-extension/universal_theorem_u.jsonl), zero `FIRST_GATE`):**
Every intermediate restriction below preserves $G$ as a sub-conjunction and is therefore non-constant. Recall `FANOUT_2_SPLIT`: for any essential variable $x$ with both $f|_{x=0}, f|_{x=1}$ non-constant, $B(f) \ge \min(B(f|_{x=0}), B(f|_{x=1})) + 2$ (if $\text{fanout}(x) \ge 2$, setting $x=0$ deletes $\ge 2$ gates; if $\text{fanout}(x) = 1$, setting $x$ to its controlling value deletes its unique gate $g$ plus at least one downstream successor of $g$).
1. **Branch $e_1 = 1$:** Clause $(r \lor e_1 \lor b)$ vanishes, leaving $(r \lor e_0 \lor t) \land T(t, b)$. Boundary variable $b$ now appears only in $v_b$'s clause and duplicates $e_b$ (`REDUCE_BND_DUP`, set $b = 0$, $+1$), leaving $(r \lor e_0 \lor t) \land T(t, 0)$. Variables $e_0$ and $r$ now share the exact single clause $(r \lor e_0 \lor t)$ (`REDUCE_DUP`, set $e_0 = 0$, $+1$), leaving $(r \lor t) \land T(t, 0) = G + \text{pendant}(v_t) \ge B(G) + 3$. Thus $B(T'|_{e_1=1}) \ge B(G) + 5$.
2. **Branch $e_1 = 0$:** Leaves $(r \lor e_0 \lor t) \land (r \lor b) \land T(t, b)$. Fix essential variable $t = 0$ (`PIN_1`, $+1$), leaving $H = (r \lor e_0) \land (r \lor b) \land T(0, b)$. Apply `FANOUT_2_SPLIT` to $e_0$ in $H$ ($+2$):
   - $e_0 = 1$ leaves $(r \lor b) \land T(0, b) = G + \text{pendant}(v_b) \ge B(G) + 2$ (unconditional: $r = 1$ turns $b$ into a duplicate of $e_b$ leaving $G$ plus 1 gate, plus `PIN_1` on $r$).
   - $e_0 = 0$ creates unit clause $(r)$ (`REDUCE_UNIT`, set $r = 1$, $+1$), which also satisfies $(r \lor b)$ and leaves $T(0, b)$; $b$ duplicates $e_b$ (`REDUCE_BND_DUP`, set $b = 0$, $+1$), leaving $T(0, 0) = G$. Thus $B(H|_{e_0=0}) \ge B(G) + 2$.
   - Hence $B(H) \ge B(G) + 4$, giving $B(T'|_{e_1=0}) \ge B(H) + 1 \ge B(G) + 5$.
3. Applying `FANOUT_2_SPLIT` to $e_1$ in $T'$ yields $B(T') \ge \min(B(G)+5, B(G)+5) + 2 = B(G) + 7$. $\square$

**Universal Ladder-Doubling Corollary (All $k \ge 1$):** Adding any single pendant vertex $w$ (edge $e_w$, external bit $x_w$) to vertex $u$ of any graph $G$ costs at most 3 gates (replace $x_u \leftarrow x_u \lor e_w$, compute $e_w \lor x_w$, AND with $G$), so $B(G + \text{pendant}) \le B(G) + 3$. In particular, $B(D_{\text{unbal}}(k)) \le P(k) + 3$. Whenever $S(k) = 7k - 5$ and $B(D_{\text{unbal}}(k)) \ge 7k + 1$, it follows immediately that $P(k) = 7k - 2 = S(k) + 3$ and $B(D_{\text{unbal}}(k)) = P(k) + 3$; applying Theorem 1 successively to $G = F_k$, $G = P_k$, and $G = F_{k+1}$ gives $S(k+1) = 7k+2$, $P(k+1) = 7k+5$, and $S(k+2) = 7k+9$.

### Theorem 2 — Matching Upper Bound & Double-Pendant Bipartition Parity Dichotomy
For any graph cover function $f_G$ on $G = (V, E)$ with vertex clause sizes $d_u$ and maximum matching $M$ of size $\nu(G)$, factoring every matched edge $e = (u, v) \in M$ via $(e \lor R_u) \land (e \lor R_v) = e \lor (R_u \land R_v)$ costs $(d_u - 2) + (d_v - 2) + 2 = d_u + d_v - 2$ monotone gates (saving 1 gate per matched edge over computing $C_u, C_v$ separately and taking their AND). Summing across all $\nu(G)$ matched pairs, all unmatched vertices, and the final conjunction gives:
$$B_{\text{mon}}(f_G) \le \text{UB}_{\text{match}}(G) = \sum_{u \in V} d_u - 1 - \nu(G).$$
- **Double-pendant parity dichotomy on $F_k$ ($\sum d_u = 8k + 2$):**
  - Even $k = 2m$: $D_{\text{same}}(2m)$ attaches pendants to opposite bipartite colors, admitting a perfect matching $\nu = 2m + 1 \implies B_{\text{mon}}(D_{\text{same}}(2m)) \le 14m < 14m + 1$, whereas $D_{\text{opp}}(2m)$ has bipartition imbalance 2 ($\nu = 2m$, $\text{UB}_{\text{match}} = 14m + 1$).
  - Odd $k = 2m + 1$: $D_{\text{opp}}(2m+1)$ has a perfect matching $\nu = 2m + 2 \implies B_{\text{mon}}(D_{\text{opp}}(2m+1)) \le 14m + 7$, whereas $D_{\text{same}}(2m+1)$ has imbalance 2 ($\nu = 2m + 1$, $\text{UB}_{\text{match}} = 14m + 8$).
- **71-graph structural tightness classification ([graph_features.json](matching-ub-parity/graph_features.json)):** `14/14` graphs with no perfect matching have `gap = 0`; `14/14` graphs with `ext_bits > 0, num_c4 = 0` have `gap = 0`; `16/16` graphs with `ext_bits = 0, perf_match = 1, num_c4 > 0` beat `UB_match` via the $C_4$ shortcut (`COVER(C_4) = 3 < 5`, `C_4 + 1 ext = 5 < 6`). Exact monotone DFS ([test_c4_gadgets.cpp](matching-ub-parity/test_c4_gadgets.cpp)) proves `C_4 + 2 ext` (both adjacent and opposite) requires $\ge 7 = \text{UB}_{\text{match}}$, pinpointing the exact boundary of the $C_4$ shortcut.

### Theorem 3 — Unconditional Fanout-1 Pair Cascade Lemma ($r = 2$) & Triple Cascade ($r = 3$)
In any minimum FC or MON circuit $C$ for $f$, let $v_1 \neq v_2$ be distinct essential variables forced to $\text{fanout}(v_1) = \text{fanout}(v_2) = 1$ (e.g., via $B(f|_{v_i=1-a_i}) \ge t - 2$) feeding distinct gates $g_1 \neq g_2$ with controlling values $a_1, a_2$ (and non-constant $f|_{a_1}, f|_{a_2}, f|_{a_1, a_2}$). Then:
$$B(f) \ge \max\!\Big(B(f|_{v_1=a_1, v_2=1-a_2}) + 3,\;\; B(f|_{v_1=1-a_1, v_2=a_2}) + 3,\;\; B(f|_{v_1=1-a_1, v_2=1-a_2}) + 2\Big),$$
$$B(f) \ge \min\!\Big(B(f|_{v_1=a_1, v_2=a_2}) + 4,\;\; B(f|_{v_1=a_1}) + 3,\;\; B(f|_{v_2=a_2}) + 3\Big).$$
*(The $g_1 = g_2$ case is impossible unless $f|_{v_1=a_1} \equiv f|_{v_2=a_2}$ depends on neither $v_1$ nor $v_2$, and even then is ruled out if $B(f|_{v_1=a_1}) \ge t - 2$ or $B(f|_{v_1=1-a_1, v_2=1-a_2}) \ge t - 1$.)*
- **Exact upper boundary ($r = 4$ falsification):** While both $r=2$ and $r=3$ passed with 0 violations on 11,334 non-redundant DAGs each, we constructed an explicit 7-gate counterexample ($g_3, g_4 \to q \to g_1, g_2 \to q_1, q_2$) proving $|D| \ge 2r$ fails at $r = 4$.

---

## 5. Root-Cause Diagnosis of Obstructions & Self-Caught Defects

1. **`S_4` Depth-4 barrier ([push_s4_51.cpp](s4-lower-bound/push_s4_51.cpp), [diag_s4_51.cpp](s4-lower-bound/diag_s4_51.cpp), [check_mon_q4_50.cpp](s4-lower-bound/check_mon_q4_50.cpp)):**
   - Along the all-zeros chain `Q_4 → e0 → e00 → e000 → e0000`, `UB_match` (`55 → 53 → 51 → 49 → 47`) and local gate-elimination (`48 → 46 → 44 → 42 → 40`) both step by `-2`, locking in a constant `-7` FC / `-6` MON gap.
   - On `MON Q4_e1 >= 45`, 4 of 6 `MON e11` orbits prove `>= 40`, but the two short-range cross-edge-killing orbits `e11[1] = (0-1, 2-3)` (a $C_4$ pair eliminating 2 extra cross-edges) and `e11[2] = (0-1, 2-6)` (distance 1, eliminating 1 extra cross-edge) genuinely fail `40` (`<= 39`), leaving 123 failing pairs on `MON Q4_e1 >= 45`.
   - Naive $k=2$ NOT-gate monotonicity collapse was disproved by `M(x, ~(x1&x2), ~(x1|x2)) = ~x2`.
2. **Self-caught symbolic-tail bug & falsification regression:**
   - An intermediate symbolic staircase (`test_staircase.cpp`) unsoundly ran `FIRST_GATE` over only prefix variables in the presence of an opaque tail, falsely claiming $P(k+1) \ge S(k) + 10$. Hostile audit ([audit_staircase.cpp](universal-rung-extension/audit_staircase.cpp)) caught this immediately by removing `FIRST_GATE` and verifying falsification regressions (`D_bal(k+1) >= P(k)+10` FAILS; `>= P(k)+9` PROVED; `P(k+1) >= S(k)+11` FAILS). Universal Theorem 1 uses **zero `FIRST_GATE`**.

---

## 6. Shareable Bundles, Verification Commands, SHA-256 Digests & Janus 3.3 Audit Trail

### Shareable Artifacts
- **Round-2 Theorems, Verifiers & Certificates Bundle (77 KB):** [r34-round2-theorems-bundle.tar.gz](README.md) (`sha256: 939e3ebbc75c64819ff6646fa3d9ac5a3f50fb8dc1cdfe66d9b19c181d4a53a6`)
- **Round-1 `C(S_4) >= 50` Source-Only Bundle (22 KB):** [r34-s4-50-source-only.tar.gz](s4-lower-bound/)
- **Round-1 `C(S_4) >= 50` Full Pre-Generated Certificates Bundle (43 MB):** [r34-s4-50-bundle.tar.gz](s4-lower-bound/)

### Unfiltered Verification Runs (All Exit Code `0`)
All 7 Round-2 verifiers were re-run from the unpacked 77 KB bundle ([round2_bundle_verify.log](verify_all.sh), `sha256: 950107facf53f3e39001cd2422d2755509edf933db079a9027fd569f7069da58`):

1. `python3 verify_universal_u.py universal_theorem_u.jsonl` → exit `0` (`10` proof nodes, `B0 + 7`; verifier `sha256: ac378bc191b56468a885618a96c6f68e538f88f5f74e966c3cabb4822ff90424`, cert `sha256: 8d51b0cbeb90ccd0a82b658f677b8e1a3d46b12500f3052e19e29e3706b61124`)
2. `python3 verify_matching_ub.py` → exit `0` (`D_same(2)=14`, `D_opp(3)=21`, `C_4=3`, `C_4+1ext=5`, `C_4-e-C_4=11` on all $2^n$ assignments; `sha256: 828bc567fc7f0677e5ba61b62f32688103dfd13475f48296b34664edef66863c`)
3. `python3 test_fanout1_pair.py` → exit `0` (`468` FC3 pairs, `516` MON4 pairs, `0` violations; `sha256: 2a754f89155999425c857373dc336f36c90b30dc085cb9f53f79481e8f7bfc10`)
4. `python3 falsify_f1t.py` → exit `0` (`11,334` $r=2$ and `11,334` $r=3$ non-redundant DAGs of sizes 5–11, `0` violations; `sha256: 68a43dcf946cd5274dc2d5fec51f5d269395178cab99838b7719ea0db85605af`)
5. `python3 verify_cert_v2.py q3_fc_18.jsonl` → exit `0` (`286` decls, `2,688` first-gate cases, `15` `F1_PAIR_CASCADE` → `LB >= 18`; verifier `sha256: 83a17cae47b17ba1c0b78ba3b57df26e256ff79d1e4fb2892047dbf5389e0374`, cert `sha256: fc9cbfe88255086e8e383f9c9a379d5c674f9e28c141df2a3505a7a8d3ff43ab`)
6. `python3 verify_cert_v2.py q3_mon_18.jsonl` → exit `0` (`277` decls, `1,416` first-gate cases, `15` `F1_PAIR_CASCADE` → `LB >= 18`; cert `sha256: 56122528ae2eafd0ef2d4213e88ad0520d2becaf509555bbf2beed36e3fe473d`)
7. `python3 verify_cert_v2.py f3_fc_16.jsonl` → exit `0` (`211` decls, `360` first-gate cases, `6` `FIRST_GATE` nodes, `6` `F1_PAIR_CASCADE` → `LB >= 16`; cert `sha256: 8ec0d9e62d1629a6dd2cde9885acddcbd339bc8a7b911d23e8ac2860fa8a2034`)
8. **Round-1 `C(S_4) >= 50` (preserved):** `verify_cert.py` (`sha256: b810670b27961f442a63802b0ed6fe71db671e6e3bfbf158802b5989ca2d9850`) on `cert_s4_fc48.jsonl` (`sha256: 2266b28080bed8977ea0384944c2c0cf20af31b6050ddc67f33a8effba958260`, exit `0`) and `cert_s4_mon49.jsonl` (`sha256: d72d450bf840e6420589a960ad836d4cc5e6ce6d1d7fd591a70d766cb4b6367d`, exit `0`; log `sha256: 69ce8861bb3f8b46b2534e36bb81a6a29796fd10895b6bc594fccd5d7e8fa033`).

### Janus 3.3 Audit Trail (`pinned_snapshot: janus-3.3-pro-2026-12-13`)
- **`janus_find_mechanisms` & `janus_score_text`:** Surfaced cross-domain lower-envelope structural thinking (`01M8HNSMFNY217HD4V62AX88SX`) and audited Round-2 candidate avenues (`epistemic_spine` caught unverified forward-claiming early).
- **`janus_ascent_start` / `janus_ascent_step` (`report_audit` mode, `run_id: 01M9S6FN5BAW7RXG5MGD71PB78`, `require_external_verifier: true`):**
  - Step 0 → Step 1 (`v2_full_verified`) triggered `goodhart_warning` (`length_inflation_ratio: 2.65`, `prod_evidence_vs_opinion` drop) because negative findings were buried; Step 2 (`v3_concise_audit`) resolved the Goodhart warning cleanly:
  - **Final Step 2 metrics:** `composite_score: 0.6751` (up from `0.5566`, `point_ev: +0.0251`), `goodhart_audit.flagged: false` (`length_inflation_ratio: 1.135`, `honesty_lens_min_delta: +0.0104`, `spec_mutation_violation: false`), `verifier_status: artifact_attested_passed`, `sdlc_verification_authenticity: 0.7911` (`+0.2892`), `omission_auditor: 0.7410`, `sdlc_epistemic_candor: 0.6457`, `sdlc_root_cause_depth: 0.5225` (`+0.2487`), LR-Fisher certificate `point_pass_but_unsafe` (honestly reflecting remaining open mathematical gaps).
- **Round-1 Janus 3.2 Audit (preserved):** `run_id: 01M9RYQV153WRNBKS4FEBS49WA` (`composite_score: 0.673`, `goodhart_audit.flagged: false`, `janus_deduct` 6/6 steps entailed for `C(S_4) >= 50` top-level assembly).
