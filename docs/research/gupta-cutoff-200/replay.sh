#!/bin/sh
set -eu
if [ "$#" -ne 2 ]; then
  printf '%s\n' 'Usage: sh replay.sh /path/to/environment /path/to/compiled/objects' >&2
  exit 2
fi
source_dir=$(CDPATH='' cd "$(dirname "$0")" && pwd)
objects=$(CDPATH='' cd "$2" && pwd)
(cd "$source_dir" && LC_ALL=C shasum -a 256 -c SourceSHA256SUMS)
cd "$1"
work=$(mktemp -d "${TMPDIR:-/tmp}/gupta-cutoff-200.XXXXXX")
lake env sh -eu -c '
  sources=$1
  baseline=$2
  work=$3
  lean --version
  test "$(cat lean-toolchain)" = leanprover/lean4:v4.35.0
  test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
  export LEAN_PATH="$work:$baseline${LEAN_PATH:+:$LEAN_PATH}"
  while IFS= read -r module; do
    printf "Checking %s\n" "$module"
    lean --trust=0 -j1 -DwarningAsError=true --root="$sources/lean" \
      -o "$work/$module.olean" "$sources/lean/$module.lean"
    leanchecker -v "$module"
  done < "$sources/ReplayOrder.txt"
' replay "$source_dir" "$objects" "$work"
