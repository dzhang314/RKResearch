#!/usr/bin/env python3
"""Exact canonical replay receipt for the frozen panel."""
from pathlib import Path
import gzip,hashlib
import analytic_program as AP
import analytic_run as AR
B=Path(__file__).resolve().parent
def sha(b):return hashlib.sha256(b).hexdigest()
def raw(n):return gzip.decompress((B/n).read_bytes())
R=AP.read(B/'expected-reference.json');P=AP.read(B/'expected-primary.json');C=AP.read(B/'expected-chart.json')
assert AP.read(B/'model-reference-checks.json')==R
assert sha((B/'catalog.json').read_bytes())==R['catalogSHA256']
assert sha(raw('references.json.gz'))==R['referencesSHA256']
assert sha(raw('local-observations.json.gz'))==P['coverage']['localSHA256']
assert sha(raw('global-observations.json.gz'))==P['coverage']['globalSHA256']
assert AR.compact(AP.read(B/'summary.json.gz'))==P
assert sha(raw('chart-local.json.gz'))==C['local']['rawSHA256']
assert sha(raw('chart-global.json.gz'))==C['global_']['rawSHA256']
assert AP.read(B/'chart-summary.json.gz')==C
assert AP.read(B/'structural-audit.json')==AP.read(B/'expected-structural.json')
print('All certified reference, primary, physical-chart and structural replay hashes/receipts match.')
