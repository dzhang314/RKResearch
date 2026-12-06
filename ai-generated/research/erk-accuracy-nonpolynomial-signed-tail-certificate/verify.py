#!/usr/bin/env python3
"""Verify the canonical replay artifact and frozen compact summary."""
from pathlib import Path
import argparse,gzip,hashlib,json
p=argparse.ArgumentParser();p.add_argument('artifact');a=p.parse_args()
expected=json.loads((Path(__file__).resolve().parent/'expected.json').read_text())
raw=gzip.decompress(Path(a.artifact).read_bytes())
assert hashlib.sha256(raw).hexdigest()==expected['rawSHA256']
x=json.loads(raw);assert x['summary']==expected['summary']
assert len(x['records'])==1872 and sum(r['signedSubset']for r in x['records'])==288
assert len(x['flows'])==168
print('PASS: all 1872 direct and 288 signed rows, 168 flow cells, frozen raw hash and summary')
