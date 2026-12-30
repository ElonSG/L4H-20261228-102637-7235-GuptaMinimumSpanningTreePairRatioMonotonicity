#!/bin/sh

set -eu

if [ "$#" -ne 1 ]; then
  printf '%s\n' 'Usage: sh Replay.sh /path/to/lean/environment' >&2
  exit 2
fi

source_root=$(CDPATH='' cd "$(dirname "$0")" && pwd)
cd "$1"
output_root=$(mktemp -d "${TMPDIR:-/tmp}/gupta-tail-replay.XXXXXX")

lake env sh -eu -c '
  source_root=$1
  output_root=$2
  lean --version
  test "$(cat lean-toolchain)" = leanprover/lean4:v4.35.0
  test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
  export LEAN_PATH="$output_root${LEAN_PATH:+:$LEAN_PATH}"
  while IFS= read -r module; do
    printf "%s\n" "Checking $module"
    lean --trust=0 -j1 -DwarningAsError=true --root="$source_root/lean" \
      -o "$output_root/$module.olean" "$source_root/lean/$module.lean"
    leanchecker -v "$module"
  done < "$source_root/ReplayOrder.txt"
' replay "$source_root" "$output_root"
