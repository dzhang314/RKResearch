#!/usr/bin/env python3
import hashlib,gzip
from pathlib import Path
import analytic_program as AP
import signed_depth as D
B=Path(__file__).resolve().parent
E=AP.read(B/'expected-summary.json')
assert hashlib.sha256(gzip.decompress((B/'observations.json.gz').read_bytes())).hexdigest()==E['coverage']['rawSHA256']
assert D.compact(AP.read(B/'summary.json.gz'))==E
print('All six-grade signed-depth raw/compact receipts match.')
