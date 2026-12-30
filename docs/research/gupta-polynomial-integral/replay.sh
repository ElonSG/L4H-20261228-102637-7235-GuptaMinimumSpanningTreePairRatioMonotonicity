#!/bin/sh
set -eu

if [ "$#" -ne 2 ]; then
  printf '%s\n' 'Usage: sh replay.sh LEAN_ENV PREREQUISITE_DIR' >&2
  exit 2
fi

lean_env=$(CDPATH= cd -- "$1" && pwd)
prerequisites=$(CDPATH= cd -- "$2" && pwd)
bundle=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
ratios="$bundle/../gupta-finite-ratios"
proof_dir=$(mktemp -d)
trap 'rm -rf "$proof_dir"' EXIT

(cd "$bundle" && LC_ALL=C shasum -a 256 -c SHA256SUMS)
(cd "$ratios" && LC_ALL=C shasum -a 256 -c SHA256SUMS)
(cd "$prerequisites" && LC_ALL=C shasum -a 256 -c "$ratios/SHA256SUMS.prerequisites")
while read -r digest filename; do
  cp "$prerequisites/$filename" "$proof_dir/$filename"
done < "$ratios/SHA256SUMS.prerequisites"
cp "$ratios"/GuptaRelabel.lean "$ratios"/GuptaMergerCount.lean "$ratios"/GuptaHarmonicWeight.lean "$proof_dir/"
cp "$bundle"/*.lean "$proof_dir/"
cd "$lean_env"
test "$(cat lean-toolchain)" = 'leanprover/lean4:v4.35.0'
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = '56a005855ea17e0b0958f73ec801ae140b0a1679'
export LEAN_PATH="$proof_dir:$(lake env printenv LEAN_PATH)"
for module in Target CutReachability ComponentEvent ComponentOrderBijection \
  ComponentOrderCounting ComponentOrderSum ComponentUniformRestriction GuptaComponentCount \
  GuptaSizeExpectation GuptaRelabel GuptaMergerCount GuptaWeightDifference \
  FiniteRankHazard GuptaOccupancy GuptaHarmonicWeight GuptaBetaDifference GuptaBetaBounds \
  GuptaComponentIntegral GuptaPolynomialEvaluation GuptaSizeIntegral GuptaStandardConnectivity \
  GuptaWeightIntegral
do
  printf 'Compile %s\n' "$module"
  lean --trust=0 -j1 -DwarningAsError=true --root="$proof_dir" \
    -o "$proof_dir/$module.olean" "$proof_dir/$module.lean"
done
for module in GuptaBetaDifference GuptaBetaBounds GuptaComponentIntegral GuptaPolynomialEvaluation \
  GuptaSizeIntegral GuptaStandardConnectivity GuptaWeightIntegral
do
  leanchecker -v "$module"
done
