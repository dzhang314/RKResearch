#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
d=ai-generated/research/sdirk8-clean-gamma-compact-arithmetic
R=ai-generated/lean/RKCert/ReviewedNative
C=ai-generated/research/sdirk-eight-depth-nine-source-projective-singular-residue-cuts/controls.json
K=ai-generated/research/sdirk-eight-depth-nine-source-projective-regular-residue-cuts/controls.json
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python -B "$d/D3-taylor-resultant-v2.py" "$R" "$C" --emit > "$tmp/d3.log"
grep -q 'D3 TAYLOR RESULTANT EXACT 466e5186e45bb680837cfff8525533b124a6b62a2ead34119e85a6b650eb1a37' "$tmp/d3.log"
python3 - "$tmp" <<'PY'
import sys,json,struct,gzip,base64,hashlib,pathlib
p=pathlib.Path(sys.argv[1])
o=json.loads((p/'d3.log').read_text().splitlines()[-1]); a=o['coeffs']
raw=struct.pack('<'+'H'*len(a),*a)
assert hashlib.sha256(raw).hexdigest()=='b690af3a8e0a4e5b9699b9c8d6a19444433e273e52d407ff612abc92137828fa'
(p/'D3.b64').write_bytes(base64.b64encode(gzip.compress(raw,mtime=0)))
PY
echo 'D3 exact resultant 466e5186e45bb680837cfff8525533b124a6b62a2ead34119e85a6b650eb1a37'
python -B "$d/D2-taylor-gcd.py" "$R" "$C" "$tmp/D3.b64" --capture-tapes > "$tmp/d2.log"
grep -q 'D2+EXACT JOINT SUPPORT RECEIPT a24e2e59ab35375d8b7c1e016f6b95986b607bf424edff7bae3de09b57e4454f' "$tmp/d2.log"
sed -n 's/^SUPPORTTAPE_B64 //p' "$tmp/d2.log" > "$tmp/support.b64"
test -s "$tmp/support.b64"
echo 'Joint support degree 489 a24e2e59ab35375d8b7c1e016f6b95986b607bf424edff7bae3de09b57e4454f'
python -B "$d/joint-remainders-modrad.py" "$R" "$C" "$tmp/support.b64" --capture-tape > "$tmp/rem.log"
grep -q 'JOINT REMAINDERS MOD RAD489 EXACT 4a8d6fba2c7c51669d0b5f5c9f10ecdc83e4b3930a3091e5c318a388bb4b5186' "$tmp/rem.log"
sed -n 's/^REM_TAPE_B64 //p' "$tmp/rem.log" > "$tmp/rem.b64"
test -s "$tmp/rem.b64"
echo 'Reduced remainder exact 4a8d6fba2c7c51669d0b5f5c9f10ecdc83e4b3930a3091e5c318a388bb4b5186'
python -B "$d/joint-fibres-modrad.py" "$R" "$C" "$K" "$tmp/rem.b64" > "$tmp/fib.log"
grep -q 'a22623bce5cdf3937b8f4980fe9110310af8315397365a31ef17cf86b7a46cde' "$tmp/fib.log"
echo 'Full clock fibres 258 regular +222 singular +9 vertical a22623bce5cdf3937b8f4980fe9110310af8315397365a31ef17cf86b7a46cde'
python -B "$d/regular-projective-pilot.py" "$R" "$C" "$K" > "$tmp/reg.log"
grep -q '15f1e92cc03f133c7be83e8c5b8516d4b4e462cc86a0ef819869eab3560f8994' "$tmp/reg.log"
echo 'All 328 archived regular base degrees checked 15f1e92cc03f133c7be83e8c5b8516d4b4e462cc86a0ef819869eab3560f8994'
python -B "$d/exact-vertical-row-guard.py" > "$tmp/guard.log"
grep -q '6e53d8300b10593eb4ae5ed689a58b6b522bbbfe6040ce342bbe3c7ba215df1f' "$tmp/guard.log"
echo 'Exact characteristic-zero vertical factor 6e53d8300b10593eb4ae5ed689a58b6b522bbbfe6040ce342bbe3c7ba215df1f'
python -B "$d/singular-infinity-unit-supplement.py" "$R" "$C" > "$tmp/infty.log"
grep -q 'c3df193e308d6b9f1ec9d32cfc501eba228e99fe53cfaeaaa28b715211c007c3' "$tmp/infty.log"
echo 'Ten rejected infinity charts have unit determinants c3df193e308d6b9f1ec9d32cfc501eba228e99fe53cfaeaaa28b715211c007c3'
