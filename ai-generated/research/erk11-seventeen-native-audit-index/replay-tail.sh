#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 2 ]]; then printf 'usage: %s REPOSITORY_ROOT EMPTY_BUILD_DIR\n' "$0" >&2; exit 2; fi
root="$(realpath "$1")"
tailroot="$(realpath "${RK17_TAIL_ROOT:-$root}")"
mkdir -p "$2"
out="$(realpath "$2")"
here="$(cd "$(dirname "$0")" && pwd)"
if [[ -n "$(ls -A "$out")" ]]; then printf 'build directory must start empty: %s\n' "$out" >&2; exit 2; fi
lean="${LEAN:-lean}"
if [[ "$lean" == */* ]]; then lean="$(realpath "$lean")"; fi
mem="${RK17_LEAN_MEMORY:-4500}"
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
while IFS= read -r rel; do
  (cd "$tailroot/$rel" && sha256sum -c manifest.sha256 >/dev/null)
done < "$here/packets.txt"
build() {
  local module="$1" src="$2"
  printf 'checking %s\n' "$module"
  (cd "$(dirname "$src")" && "$lean" -j1 -M"$mem" -o "$out/$module.olean" "$(basename "$src")")
}
bridge="$root/ai-generated/research/erk-ordinary-endpoint-bridge"
even="$root/ai-generated/research/erk-weighted-even-advance"
build Endpoint "$bridge/Endpoint.lean"
build ReviewedEndpoint "$bridge/ReviewedEndpoint.lean"
build EvenAdvance "$even/EvenAdvance.lean"
build Staircase "$even/Staircase.lean"
while IFS=$'\t' read -r module rel; do
  build "$module" "$tailroot/$rel"
done < "$here/modules.tsv"
(cd "$here" && "$lean" -j1 -M"$mem" AuditExact17.lean)
