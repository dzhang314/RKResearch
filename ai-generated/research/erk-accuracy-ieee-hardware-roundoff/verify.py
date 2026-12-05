#!/usr/bin/env python3
"""Verify replay artifacts and exact native text digests against sealed evidence."""
from pathlib import Path
import json,hashlib,gzip
B=Path(__file__).resolve().parent
E=json.loads((B/'EXPECTED.json').read_text())
def hf(p):
    h=hashlib.sha256()
    with open(p,'rb')as f:
        for z in iter(lambda:f.read(1<<20),b''):h.update(z)
    return h.hexdigest()
for n,v in E['artifacts'].items():
    actual=hf(B/n);assert actual==v,(n,actual,v)
H=json.loads((B/'hardware.json').read_text())
for name,r in E['native'].items():
    h=hashlib.sha256()
    with gzip.open(B/(name+'.native.gz'),'rb')as f:
        for z in iter(lambda:f.read(1<<20),b''):h.update(z)
    assert h.hexdigest()==r['rawTextSHA256'],(name,h.hexdigest(),r)
    assert H['runs'][name]['caseInputsSHA256']==r['caseInputsSHA256']
    assert H['runs'][name]['tableInputsSHA256']==r['tableInputsSHA256']
print('All regenerated numerical artifacts, conversion audits and native bit-output hashes match.')
