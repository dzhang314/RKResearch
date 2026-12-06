#!/usr/bin/env python3
"""Check canonical full receipts and the selected readable highlights."""
from pathlib import Path
import json,hashlib
import analytic_program as AP
import analytic_run as AR
BASE=Path(__file__).resolve().parent
def read(k):return AP.read(BASE/k)
def digest(z):
    return hashlib.sha256((json.dumps(z,separators=(',',':'),allow_nan=False)+'\n').encode()).hexdigest()
L=read('local-observations.json.gz');G=read('global-observations.json.gz');C=AR.compact(read('summary.json.gz'));O=read('observable-receipt.json')
R=read('reference-receipt.json');F=[[b['id'],b['failures'],b.get('oracleFailures',[])]for b in L+G]
expected=read('expected-hashes.json')
for k,z in [('reference',R),('primary',C),('failures',F),('observable',O)]:
    assert digest(z)==expected[k],('full canonical receipt',k)
    print('PASS full receipt',k,expected[k])
assert R==read('expected-reference.json') and F==read('expected-failures.json')
assert read('structural-audit.json')==read('expected-structural.json')
assert AR.digest(L)==C['coverage']['localSHA256'] and AR.digest(G)==C['coverage']['globalSHA256']
assert AR.digest(read('catalog.json'))==R['catalogSHA256'] and AR.digest(read('references.json.gz'))==R['referenceSHA256']
for scope,name in [('local','observable-local.json.gz'),('global_','observable-global.json.gz')]:
    Z=read(name);assert [AR.digest(v)for v in Z]==[v['rawSHA256']for v in O[scope]]
P=dict(coverage=C['coverage'],truncation=[[p,{k:v[:2]for k,v in d.items()}]for p,n,d in C['local-truncation']],
       coefficient=[[p,{k:v[:2]for k,v in d.items()}]for p,n,d in C['coefficient']],rhsRoundOnceRankConcordance=C['rhsRoundOnceRankConcordance'])
assert P==read('expected-primary-highlights.json')
def b(r):
    keep=('id','records','formats','lowerObservableChecks','linearInvariantIntervalChecks','massDriftByPrecision','strongestReversal','rawSHA256')
    x={k:r[k]for k in keep};x['comparisons']={k:v for k,v in r['comparisons'].items()if k=='truncation/intended'or k.startswith('stored')}
    x['sameR4']={k:v for k,v in r['sameStabilityPolynomialOrderFour'].items()if k=='truncation/intended'or k.startswith('stored')}
    return x
O2=dict(local=[b(r)for r in O['local']],global_=[b(r)for r in O['global_']],
        signedObservableSkill={key:[[p,{k:v for k,v in r.items()if k in ('principal','twoGrade')}]for p,r in value]for key,value in O['signedObservableSkill'].items()})
assert O2==read('expected-observable-highlights.json')
print('PASS exact reference, primary, observable raw hashes; all highlights and structural receipts')
