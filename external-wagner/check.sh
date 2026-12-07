#!/usr/bin/env bash
set -euo pipefail

source_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
project_dir="$(cd "$source_dir/.." && pwd)"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
revision=5b262124ae6c99661cf1e75bd0351cc7faab80c5

git -C "$work" init -q
git -C "$work" fetch -q --depth=1 https://github.com/jtraverso/planar-list-colouring.git "$revision"
git -C "$work" checkout -q FETCH_HEAD
cp "$project_dir"/{MainTarget,RootedTreeCore,CliqueSumBags,K5Core,CliqueSum,PlanarityModel}.lean "$source_dir"/{WagnerExistence,WagnerObstructionSource,ContourInterlacement}.lean "$work"
git -C "$work" apply "$source_dir/upstream-imports.patch"
if [[ "${1:-}" == "--unified" ]]; then
  cp "$project_dir"/*.lean "$source_dir"/*.lean "$work"
  git -C "$work" apply "$source_dir/lean435-port.patch"
elif [[ "$#" != 0 ]]; then
  printf '%s\n' 'Usage: check.sh [--unified]' >&2
  exit 2
fi
cd "$work"
lean --version
python3 "$source_dir/verify.py" --cache "$@"
lake env python3 "$source_dir/verify.py" "$@"
