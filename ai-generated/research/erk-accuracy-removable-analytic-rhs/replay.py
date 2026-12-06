#!/usr/bin/env python3
from pathlib import Path
import gzip,hashlib
import analytic_program as AP
import analytic_run as AR
B=Path(__file__).resolve().parent
def sha(b):return hashlib.sha256(b).hexdigest()
def raw(n):return gzip.decompress((B/n).read_bytes())
def eq(n,m):assert AP.read(B/n)==AP.read(B/m),n
r=AP.read(B/'expected-reference.json');p=AP.read(B/'expected-primary.json');l=AP.read(B/'expected-literal.json')
eq('reference-receipt.json','expected-reference.json')
assert sha((B/'catalog.json').read_bytes())==r['modelSHA256']
assert sha(raw('references.json.gz'))==r['referenceSHA256']
assert sha(raw('local-observations.json.gz'))==p['coverage']['localSHA256']
assert sha(raw('global-observations.json.gz'))==p['coverage']['globalSHA256']
assert AR.compact(AP.read(B/'summary.json.gz'))==p
assert sha(raw('literal-local.json.gz'))==l['local']['rawSHA256']
assert sha(raw('literal-global.json.gz'))==l['global_']['rawSHA256']
eq('literal-summary.json','expected-literal.json')
eq('structural-audit.json','expected-structural.json')
eq('outlier.json','expected-outlier.json')
print('All validated reference, primary, literal, structural and focused outlier receipts match.')
