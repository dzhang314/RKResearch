#!/usr/bin/env python3
"""Verify semantic reference/primary receipts plus exact regenerated hashes."""
from pathlib import Path
import analytic_program as AP
import analytic_run as AR
BASE=Path(__file__).resolve().parent
def read(name):return AP.read(BASE/name)
L=read('local-observations.json.gz');G=read('global-observations.json.gz')
C=read('covariance-summary.json');W=read('covariance-receipt.json')
actual={
 'reference':read('reference-receipt.json'),
 'primary':AR.compact(read('summary.json.gz')),
 'failures':[[b['id'],b['failures'],b.get('oracleFailures',[])]for b in L+G],
 'structural':read('structural-audit.json'),
 'covariance':W,
 'guards':read('guard-diagnostics.json')}
for k,v in actual.items():
    assert v==read('expected-'+k+'.json'),('receipt differs',k)
    print('PASS',k,'receipt')
keys=read('independent-replay.json')['canonicalReceiptSHA256']
for k,h in keys.items():assert AR.digest(actual[k])==h,('canonical hash differs',k)
assert AR.digest(L)==actual['primary']['coverage']['localSHA256']
assert AR.digest(G)==actual['primary']['coverage']['globalSHA256']
assert AR.digest(read('covariance-local.json.gz'))==W['local']['rawSHA256']
assert AR.digest(read('covariance-global.json.gz'))==W['global_']['rawSHA256']
assert AR.digest(C)==W['summarySHA256']
assert AR.digest(read('catalog.json'))==actual['reference']['catalogSHA256']
assert AR.digest(read('references.json.gz'))==actual['reference']['referenceSHA256']
print('PASS exact canonical raw hashes, references, component bound data and all regenerated summary receipts')
