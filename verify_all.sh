#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

echo "=== [1/8] Universal Rung-Extension Theorem (10-node certificate) ==="
python3 "$ROOT/universal-rung-extension/verify_universal_u.py" \
        "$ROOT/universal-rung-extension/universal_theorem_u.jsonl"

echo ""
echo "=== [2/8] Matching UB & Double-Pendant Parity (exhaustive 2^n circuits) ==="
python3 "$ROOT/matching-ub-parity/verify_matching_ub.py"

echo ""
echo "=== [3/8] Fanout-1 Pair Cascade exhaustive soundness (468 FC3 + 516 MON4 pairs) ==="
python3 "$ROOT/fanout1-cascade-q3/test_fanout1_pair.py"

echo ""
echo "=== [4/8] Fanout-1 Pair & Triple Cascade DAG audit (22,668 non-redundant DAGs) ==="
python3 "$ROOT/fanout1-cascade-q3/falsify_f1t.py"

echo ""
echo "=== [5/8] COVER(Q_3) FC >= 18 certificate ==="
python3 "$ROOT/fanout1-cascade-q3/verify_cert_v2.py" \
        "$ROOT/fanout1-cascade-q3/q3_fc_18.jsonl"

echo ""
echo "=== [6/8] COVER(Q_3) MON >= 18 certificate ==="
python3 "$ROOT/fanout1-cascade-q3/verify_cert_v2.py" \
        "$ROOT/fanout1-cascade-q3/q3_mon_18.jsonl"

echo ""
echo "=== [7/8] COVER(F_3) FC >= 16 certificate (Zenodo 25167495 exact bound) ==="
python3 "$ROOT/fanout1-cascade-q3/verify_cert_v2.py" \
        "$ROOT/fanout1-cascade-q3/f3_fc_16.jsonl"

echo ""
echo "=== [8/8] Round-1 S_4 lemmas exhaustive soundness (FC3 + MON4 + 19 regressions) ==="
python3 "$ROOT/s4-lower-bound/test_lemmas_exhaustive.py"

echo ""
echo "ALL 8 ZERO-DEPENDENCY VERIFICATION CHECKS PASSED (exit 0)."
echo "To regenerate & verify the 253 MB S_4 >= 50 certificates (~13s on 32 cores), see README.md."
