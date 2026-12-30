#!/bin/sh
set -eu

if [ "$#" -ne 2 ]; then
  printf '%s\n' 'Usage: sh replay.sh LEAN_ENV PREREQUISITE_DIR' >&2
  exit 2
fi

lean_env=$(CDPATH= cd -- "$1" && pwd)
prerequisites=$(CDPATH= cd -- "$2" && pwd)
bundle=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

(cd "$bundle" && LC_ALL=C shasum -a 256 -c SHA256SUMS)
(cd "$prerequisites" && LC_ALL=C shasum -a 256 -c "$bundle/SHA256SUMS.prerequisites")
while read -r digest filename; do
  cp "$prerequisites/$filename" "$work/$filename"
done < "$bundle/SHA256SUMS.prerequisites"
cp "$bundle"/*.lean "$work/"

(
  cd "$lean_env"
  test "$(cat lean-toolchain)" = 'leanprover/lean4:v4.35.0'
  test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = '56a005855ea17e0b0958f73ec801ae140b0a1679'
  checked_path=$(lake env printenv LEAN_PATH)
  for module in Target CutReachability ComponentEvent ComponentOrderBijection \
    ComponentOrderCounting ComponentOrderSum ComponentUniformRestriction GuptaComponentCount \
    GuptaSizeExpectation GuptaRelabel GuptaMergerCount GuptaWeightDifference \
    FiniteRankHazard GuptaOccupancy GuptaHarmonicWeight GuptaOrderedPrefixReward \
    GuptaDegreeIncrement GuptaBlockReward GuptaBlockDegree GuptaDeficit GuptaMeanDegreeScore \
    GuptaEdgePairCounting GuptaPairRelabel GuptaEdgeRatios GuptaRationalTail
  do
    printf 'Compile %s\n' "$module"
    lake env env LEAN_PATH="$work:$checked_path" lean --trust=0 -j1 -DwarningAsError=true \
      --root="$work" -o "$work/$module.olean" "$work/$module.lean"
  done
  for module in GuptaMeanDegreeScore GuptaEdgeRatios GuptaRationalTail; do
    lake env env LEAN_PATH="$work:$checked_path" leanchecker -v "$module"
  done
)

for program in check_degree_score check_edge_ratios; do
  rustc --edition=2021 -O -D warnings "$bundle/$program.rs" -o "$work/$program"
  "$work/$program"
done
