"""Compute all intended-tableau raw and canonical conditioning profiles."""
from catalog import catalog,load_file
from conditioning import *
from pathlib import Path
import argparse,json,gzip,hashlib,time,sys
P=argparse.ArgumentParser();P.add_argument('--repo',type=Path,required=True);args=P.parse_args()
ctx.prec=448
T,H=catalog(args.repo);OUT={}
old=load_file(args.repo/'erk-accuracy-measures-high-order-trajectory'/'scores.json')
for f in ('erk-accuracy-measures-high-order-trajectory/scores.json','erk-accuracy-scalar-minimax-profile/scalar-input-hashes.json','erk-accuracy-scalar-minimax-profile/scalar-groups.json.gz','erk-accuracy-scalar-minimax-profile/scalar_profile.py'):
    H[f]=hashlib.sha256((args.repo/f).read_bytes()).hexdigest()
def pad(P,s,z):return list(P)+[z]*(s-len(P))
for k,z in sorted(T.items()):
    t=time.monotonic();ctx.prec=448;D=Domain(z);A=z['table'];B,red=quotient(D,A)
    C,E=D.numbers(A),D.numbers(B);U,V=profile(C),profile(E);s=len(A[1])
    zero=Q(0)if z['kind']=='rational'else arb(0)
    for p,q in zip(U[:2],V[:2]):
        assert all(nonnegative(x-y)for x,y in zip(pad(p,s,zero),pad(q,s,zero)))
    assert all(equal(x,y)for x,y in zip(pad(U[2],s+1,zero),pad(V[2],s+1,zero)))
    a,b=scores(C,U),scores(E,V)
    if k in old:assert math.isclose(float(a['W1']),old[k]['absolutePathMajorant'],rel_tol=1e-12)
    row={f:v for f,v in z.items()if f not in ('table','ring')}
    def prof(x):return {n:[list(endpoints(v))for v in p]for n,p in zip(('W','D1','R'),x)}
    row.update(reduction=red,raw={n:list(endpoints(v))for n,v in a.items()},canonical={n:list(endpoints(v))for n,v in b.items()},
               rawProfiles=prof(U),canonicalProfiles=prof(V),format={str(q):rounded_static(D,A,q)for q in (11,24,53)})
    OUT[k]=row;Domain.value.cache_clear()
    def mid(x):return float(Q(x))if not isinstance(x,arb)else float(x.mid())
    print(k,z['order'],s,red['stagesAfterReduction'],red['canonicalCertified'],
          'W',mid(a['W1']),mid(b['W1']),'D1max',mid(a['D1max']),mid(b['D1max']),
          round(time.monotonic()-t,2),'s',flush=True)
with gzip.GzipFile('conditioning-scores.json.gz','wb',mtime=0)as f:f.write(json.dumps(OUT,sort_keys=True,separators=(',',':'),allow_nan=False).encode())
Path('input-hashes.json').write_text(json.dumps(H,sort_keys=True,indent=1)+'\n')
