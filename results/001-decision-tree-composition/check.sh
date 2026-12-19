#!/bin/sh
set -eu
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build"
for module in Blocks Delay Price Layers Promises Agreement Example Gap Vector Offers Halves Parts Verdict Batch Chooser Verify
do
  lean -DwarningAsError=true -o "$build/$module.olean" "$module.lean"
done
