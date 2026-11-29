#!/bin/sh
set -eu
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 -B build21.py --emit "$tmp/literal21.json.gz" --trace "$tmp/raw21.json.gz"
gzip -dc "$tmp/literal21.json.gz" > "$tmp/literal21.json"
(cd "$tmp"; sha256sum -c "$OLDPWD/literal.sha256")
python3 -B replay_sources21.py "$tmp/literal21.json.gz" "$tmp/raw21.json.gz"
python3 -B independent_modular.py "$tmp/literal21.json.gz"
