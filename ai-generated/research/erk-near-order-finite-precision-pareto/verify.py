from pathlib import Path
import hashlib,json
B=Path(__file__).resolve().parent
S=json.loads((B/'EXPECTED.json').read_text())
for k,v in S.items():
 h=hashlib.sha256((B/k).read_bytes()).hexdigest();assert h==v,(k,h,v)
print('All regenerated exact profiles, reference bounds, actual blocks and numerical summaries match.')
