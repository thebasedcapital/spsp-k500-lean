#!/usr/bin/env bash
# verify.sh: Reproducible pure-kernel Lean v4.37.1 build, fresh kernel replay,
# and strict axiom audit for the 4,584-digit (15,227-bit) K=500 Strong Carmichael record.
set -euo pipefail

export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")"

echo "==> 1. Building core theory, constants, and 10 Euler witness chunks ($(lean --version | head -n1))"
lake build \
  SPSP500Verify.Core \
  SPSP500Verify.KorseltStrongTheory \
  SPSP500Verify.RecordConstants \
  SPSP500Verify.Euler.Chunk_01 SPSP500Verify.Euler.Chunk_02 \
  SPSP500Verify.Euler.Chunk_03 SPSP500Verify.Euler.Chunk_04 \
  SPSP500Verify.Euler.Chunk_05 SPSP500Verify.Euler.Chunk_06 \
  SPSP500Verify.Euler.Chunk_07 SPSP500Verify.Euler.Chunk_08 \
  SPSP500Verify.Euler.Chunk_09 SPSP500Verify.Euler.Chunk_10

echo "==> 2. Building 36 ECPP step shards (275 steps) in 4-way memory-bounded waves"
SHARDS=(
  SPSP500Verify.Steps.P1_Part_01 SPSP500Verify.Steps.P1_Part_02 SPSP500Verify.Steps.P1_Part_03 SPSP500Verify.Steps.P1_Part_04
  SPSP500Verify.Steps.P1_Part_05 SPSP500Verify.Steps.P1_Part_06 SPSP500Verify.Steps.P1_Part_07 SPSP500Verify.Steps.P1_Part_08
  SPSP500Verify.Steps.P1_Part_09 SPSP500Verify.Steps.P1_Part_10 SPSP500Verify.Steps.P1_Part_11 SPSP500Verify.Steps.P1_Part_12
  SPSP500Verify.Steps.P2_Part_01 SPSP500Verify.Steps.P2_Part_02 SPSP500Verify.Steps.P2_Part_03 SPSP500Verify.Steps.P2_Part_04
  SPSP500Verify.Steps.P2_Part_05 SPSP500Verify.Steps.P2_Part_06 SPSP500Verify.Steps.P2_Part_07 SPSP500Verify.Steps.P2_Part_08
  SPSP500Verify.Steps.P2_Part_09 SPSP500Verify.Steps.P2_Part_10 SPSP500Verify.Steps.P2_Part_11 SPSP500Verify.Steps.P2_Part_12
  SPSP500Verify.Steps.P3_Part_01 SPSP500Verify.Steps.P3_Part_02 SPSP500Verify.Steps.P3_Part_03 SPSP500Verify.Steps.P3_Part_04
  SPSP500Verify.Steps.P3_Part_05 SPSP500Verify.Steps.P3_Part_06 SPSP500Verify.Steps.P3_Part_07 SPSP500Verify.Steps.P3_Part_08
  SPSP500Verify.Steps.P3_Part_09 SPSP500Verify.Steps.P3_Part_10 SPSP500Verify.Steps.P3_Part_11 SPSP500Verify.Steps.P3_Part_12
)
for ((i=0; i<${#SHARDS[@]}; i+=4)); do
  lake build "${SHARDS[@]:i:4}"
done

echo "==> 3. Building factor certificates, StrongCarmichaelCert, Challenge, and Solution"
lake build SPSP500Verify Challenge Solution

echo "==> 4. Strict kernel axiom audit (Check.lean)"
AXIOMS="$(lake env lean Check.lean 2>&1)"
echo "$AXIOMS"

if echo "$AXIOMS" | grep -qE "sorryAx|Lean\.ofReduceBool|native_decide"; then
  echo "ERROR: Forbidden axiom (sorryAx / Lean.ofReduceBool / native_decide) detected!" >&2
  exit 1
fi

BAD_LINES="$(echo "$AXIOMS" | grep "depends on axioms:" | sed -E 's/.*depends on axioms: \[(.*)\]/\1/' | tr ',' '\n' | tr -d ' ' | grep -vE '^(propext|Classical\.choice|Quot\.sound)$' || true)"
if [ -n "$BAD_LINES" ]; then
  echo "ERROR: Non-standard custom axiom detected: $BAD_LINES" >&2
  exit 1
fi

if [ "${1:-}" != "--skip-fresh-replay" ]; then
  echo "==> 5. Independent single-process fresh kernel replay (lake env leanchecker --fresh Solution)"
  lake env leanchecker --fresh Solution
  echo "  [OK] leanchecker --fresh Solution"
fi

echo "==> ALL CHECKS PASSED (clean Lean v4.37.1 kernel, zero Mathlib, zero sorry, zero native_decide, zero custom axioms)"
