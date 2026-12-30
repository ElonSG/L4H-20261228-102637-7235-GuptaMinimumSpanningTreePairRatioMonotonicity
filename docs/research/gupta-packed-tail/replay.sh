#!/bin/sh
set -eu

if [ "$#" -ne 1 ]; then
  printf '%s\n' 'Usage: sh replay.sh /path/to/lean/environment' >&2
  exit 2
fi

addendum=$(CDPATH='' cd "$(dirname "$0")" && pwd)
baseline=$(CDPATH='' cd "$addendum/../gupta-parking-tails" && pwd)
(cd "$addendum" && LC_ALL=C shasum -a 256 -c SourceSHA256SUMS)
(cd "$baseline" && LC_ALL=C shasum -a 256 -c SourceSHA256SUMS)
cd "$1"
work=$(mktemp -d "${TMPDIR:-/tmp}/gupta-packed-replay.XXXXXX")
printf 'Compiled objects: %s\n' "$work"
lake env sh -eu -c '
  baseline=$1
  addendum=$2
  work=$3
  lean --version
  test "$(cat lean-toolchain)" = leanprover/lean4:v4.35.0
  test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
  export LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}"
  for bundle in "$baseline" "$addendum"; do
    while IFS= read -r module; do
      printf "Checking %s\n" "$module"
      lean --trust=0 -j1 -DwarningAsError=true --root="$bundle/lean" \
        -o "$work/$module.olean" "$bundle/lean/$module.lean"
      leanchecker -v "$module"
    done < "$bundle/ReplayOrder.txt"
  done
' replay "$baseline" "$addendum" "$work"
