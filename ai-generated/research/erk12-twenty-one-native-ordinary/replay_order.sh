#!/usr/bin/env bash
set -euo pipefail
if (($# != 4)); then
  echo 'usage: replay_order.sh trace21.json.gz literal21.json.gz fresh-output-directory prerequisites-LEAN_PATH' >&2
  exit 64
fi
here=$(cd "$(dirname "$0")" && pwd)
attached=$here/../erk12-twenty-one-native-attachment-stock
out=$3
mkdir -p "$out/gen" "$out/split" "$out/oleans"
out=$(cd "$out" && pwd)
export LEAN_PATH="$out/oleans:$4"
export PYTHONDONTWRITEBYTECODE=1
PYTHONPATH="$attached:${PYTHONPATH:-}" python3 "$here/make_context.py" "$1" "$2" "$out/gen"
for i in $(seq 0 62); do
  n=$(printf '%02d' "$i")
  case "$i" in
    0|31|62) cp "$out/gen/Word$n.lean" "$out/split/Word$n.lean";;
    *) python3 "$here/split_word_gates.py" "$out/gen" "$i" "$out/split/Word$n.lean";;
  esac
done
(
  cd "$out/gen"
  sha256sum -c "$attached/GENERATED.sha256"
  sha256sum -c "$here/GENERATED-base.sha256"
)
(cd "$out/split"; sha256sum -c "$here/GENERATED-word.sha256")
stock=${STOCK_LEAN:-lean}
pinned=${PINNED_LEAN:-lean}
r() {
  local exe=$1 src=$2 nm
  nm=${src##*/}
  nm=${nm%.lean}
  (cd "$(dirname "$src")"; "$exe" -o "$out/oleans/$nm.olean" "$src")
}
for m in PackedRoot QuadPacked AttachCore AttachGuards; do r "$stock" "$attached/$m.lean"; done
for f in "$out/gen"/Pow[0-9][0-9].lean "$out/gen/PowersData.lean" \
         "$out/gen"/Attach[0-9][0-9].lean "$out/gen/AttachmentData.lean"; do r "$stock" "$f"; done
r "$stock" "$attached/AttachRead.lean"
r "$stock" "$here/ContextCore.lean"
for f in "$out/gen"/Memo[0-9][0-9].lean "$out/gen/MemoData.lean" \
         "$out/gen"/Form[0-9][0-9].lean "$out/gen/FormsData.lean" \
         "$out/gen/RawScalarData.lean"; do r "$stock" "$f"; done
for m in ContextRead ContextPay; do r "$stock" "$here/$m.lean"; done
# Split receipt declarations are deliberately rebuilt in isolated serial compiler processes.
for f in "$out/split"/Word[0-9][0-9].lean "$out/gen/ContextData.lean"; do r "$stock" "$f"; done
for m in RealStages RealAttach Concrete RealState RealJets RealReads LinearSource PayReal \
         RealOrderBridge RealOrder12; do r "$pinned" "$here/$m.lean"; done
