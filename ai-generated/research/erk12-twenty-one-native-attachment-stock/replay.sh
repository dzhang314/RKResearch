#!/usr/bin/env bash
set -euo pipefail
if (($# != 4)); then
  echo 'usage: LEAN=lean replay.sh trace21.json.gz literal21.json.gz fresh-output-directory prerequisites-LEAN_PATH' >&2
  exit 64
fi
here=$(cd "$(dirname "$0")" && pwd)
out=$3
mkdir -p "$out/gen" "$out/oleans"
out=$(cd "$out" && pwd)
export LEAN_PATH="$out/oleans:$4"
export PYTHONDONTWRITEBYTECODE=1
python3 "$here/make_attachment.py" "$1" "$2" "$out/gen"
(cd "$out/gen"; sha256sum -c "$here/GENERATED.sha256")
lean=${LEAN:-lean}
r() {
  local src=$1 nm
  nm=${src##*/}
  nm=${nm%.lean}
  (cd "$(dirname "$src")"; "$lean" -o "$out/oleans/$nm.olean" "$src")
}
for m in PackedRoot QuadPacked AttachCore AttachGuards; do r "$here/$m.lean"; done
for f in "$out/gen"/Pow[0-9][0-9].lean "$out/gen/PowersData.lean" \
         "$out/gen"/Attach[0-9][0-9].lean "$out/gen/AttachmentData.lean"; do r "$f"; done
r "$here/AttachRead.lean"
