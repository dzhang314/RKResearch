#!/usr/bin/env python3
"""Height-free complete U batch for zero/one collision; stable cut for larger sets."""
from fractions import Fraction as Q
from itertools import product,combinations
from collections import Counter
from functools import lru_cache
from math import gcd,lcm
from pathlib import Path
from runpy import run_path
import json,sys,contextlib,io
import sympy as S
last=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('last-clock-census.py')
oldargv=sys.argv[:]; sys.argv=[str(last)]
try:
    with contextlib.redirect_stdout(io.StringIO()):X=run_path(str(last))
finally:sys.argv=oldargv
SUNIT=tuple(sorted(X['signed_census']()));unit=X['unit']
T=run_path(str(Path(__file__).with_name('residue-mixed.py')))
red=T['red'];F=T['R']['F']
OUT=[]
zvar=S.Symbol('z')
def primP(f):
    D=lcm(*(x.denominator for x in f))
    y=[int(v*D) for v in f];g=gcd(*y)
    return S.Poly.from_list([q//g for q in y[::-1]] if g else [0],zvar,domain=S.ZZ)
@lru_cache(None)
def moments(shape,n):
    Fp=F['poly'](shape)
    j=len(shape)
    return tuple(tuple(Fp[i]*F['ym'](k+i+1,3) for i in range(j,-1,-1)) for k in range(n))
@lru_cache(None)
def rgap(a,b):return unit(a-b)
def field13_cases(entry):
    G={}
    for C,z,u,c,d in entry['mod13']:
        zz=pow(z,-1,13)
        ids=tuple(sorted(x*zz%13 for x in C if x not in (z,u)))
        iv=tuple(sorted((c*zz%13,d*zz%13)))
        G.setdefault((z,ids),set()).add(iv)
    return G
def zones(r,forced,opts):
    Z={}
    for p,L in forced:
        assert red(r,p) in (0,1)
        Z[p]={v:set(x*pow(v,-1,p)%p for x in L if x!=v) for v in L}
    for p,L,R in opts:
        q=red(r,p);assert q not in (0,1)
        Z[p]={v:set(x*pow(v,-1,p)%p for x in L if x not in (v,q*v%p)) for v in R}
    return Z
def admissible_units(r,Z):
    Q=[x for x in SUNIT if unit(x-r)]
    for p,M in Z.items():
        y=set.union(*M.values())
        Q=[o for o in Q if red(o,p) in y]
    return {k:tuple(x for x in Q if red(x,13)==k) for k in range(13)}
def scale_character(z13,Z,r):
    # A conservative small-character comparison for actual positive/negative S-units.
    P={13:[z13]}|{p:list(M) for p,M in Z.items()}
    for q in (2,3):
        Rr=[]
        for p,ss in P.items():
            if (p-1)%q:continue
            n=(p-1)//q
            g=next(pow(a,n,p) for a in range(2,p) if pow(a,n,p)!=1)
            dig={pow(g,i,p):i for i in range(q)}
            cs=tuple(dig[pow(a%p,n,p)] for a in (-1,2,3,5,7,11))
            Qq={dig[pow(b,n,p)] for b in ss}
            if len(Qq)<q:Rr.append((cs,Qq))
        if not any(all(sum(a*b for a,b in zip(cs,v))%q in S for cs,S in Rr) for v in product(range(q),repeat=6)):
            return False
    return True
def stable_cases(r,z13,idset,k,Z,U):
    m=max(0,4-k)
    if not scale_character(z13,Z,r):return
    if m==0:yield ();return
    for ids in combinations(idset,m):
        for a in product(*(U[x] for x in ids)):
            if not all(rgap(p,q) for p,q in combinations(a,2)):continue
            if not all(any(all(red(v,p) in R for v in a) for p0,R in M.items()) for p,M in Z.items()):
                continue
            yield tuple(zip(ids,a,strict=True))
def test_clocks(r,b,xx,z13,idset,late,Z,actual13,stats):
    if not unit(b) or red(b,13)!=z13: return
    if len(set(xx))!=4 or not all(F['paid'](v) for v in xx):return
    if tuple(sorted(red(v,13) for v in xx))!=idset:return
    U=tuple(sorted((b,r*b,*(v*b for v in xx))))
    if 0 in U or 1 in U or len(set(U))!=6:return
    if any(red(b,p) not in M for p,M in Z.items()):return
    # Ensure actual combined collapse support on every active prime.
    for p,pinset in actual13.items():
        if {red(v,p) for v in U}-{0}!=set(pinset):return
    N=F['offsets'](U)
    if not all(F['paid'](v) for v in N.values()):
        stats['unp body']+=1;return
    stats['paid body']+=1
    choices=[]
    for c,d in combinations(xx,2):
        if tuple(sorted((red(c,13),red(d,13)))) not in late:continue
        C,_,_=T['R']['fiber'](b,r*b,b*c)
        if F['val'](C,b*d)==0:choices.append((str(b*c),str(b*d)))
    print('PAID actual six body',str(r),str(b),list(map(str,U)),'exact mixed',choices,flush=True)
    OUT.append(dict(r=str(r),z=str(b),body=list(map(str,U)),mixed=choices))

def run_u(E):
    r=Q(E['r']);Frc=E['forced'];Opt=E['optional']
    assert not E['unknown']
    c13=field13_cases(E)
    stats=Counter();rem=[]
    for bit in range(1<<len(Opt)):
        Active=[O for i,O in enumerate(Opt) if (bit>>i)&1]
        k=len(Active);Z=zones(r,Frc,Active);Units=admissible_units(r,Z)
        active_labels={p:A for p,A,*_ in (*Frc,*Active)}
        local={}
        for key,late in c13.items():
            z13,ids=key
            G=list(stable_cases(r,z13,ids,k,Z,Units))
            if not G:continue
            local[key]=G
            stats[f'stable{k}']+=len(G)
        if not local:
            stats[f'empty{k}']+=1;continue
        if k>1:
            rem.append(dict(primes=[p for p,*_ in Active],
                            branches=[dict(z13=z13,ratios0=ids,stable=[[(k,str(x)) for k,x in a] for a in v]) for (z13,ids),v in local.items()]))
            continue
        for (z13,ids),L in local.items():
            late=c13[z13,ids]
            for K in L:
                fixed=tuple(v for k,v in K)
                W=moments((Q(1),r,*fixed),2+k)
                if k==0:
                    p=primP(W[0]).gcd(primP(W[1]))
                    stats[f'gcd{p.degree()}']+=1
                    for x in map(Q,p.ground_roots()):
                        test_clocks(r,x,fixed,z13,ids,late,Z,active_labels,stats)
                else:
                    H=F['sub'](F['mul'](W[0],W[2]),F['mul'](W[1],W[1]))
                    P=primP(H)
                    assert P.degree()>=0
                    stats['hankel tried']+=1
                    tr=primP(W[0]).gcd(primP(W[1])).gcd(primP(W[2]))
                    rr=list(map(Q,P.ground_roots()))
                    print('exact one-ghost fiber',str(r),str(z13),list(map(str,fixed)),
                          'triple gcd degree',tr.degree(),'rational Hankel roots',list(map(str,rr)),flush=True)
                    for b in rr:
                        if not unit(b) or any(red(b,p) not in M for p,M in Z.items()):continue
                        den=F['val'](W[0],b)
                        if not den:continue  # false for any true body by the separately checked mod-13 L0 guard
                        ghost=F['val'](W[1],b)/(b*den)
                        test_clocks(r,b,(*fixed,ghost),z13,ids,late,Z,active_labels,stats)
    print(r,'exact stats',dict(stats),'unhandled subsets',len(rem),'sizes',sorted(Counter(len(x['primes']) for x in rem).items()),flush=True)
    return rem
if __name__=='__main__':
    m=T['F'](13)[0]
    for C,h in T['RS']['shapes'](13)[1]:
        R=[sum(a*m[k+1,3] for k,a in enumerate(T['poly']([w for w in C if w!=c],13)))%13 for c in C]
        assert all(R)
        print('exact mod-13 L0 deletion guard',C,R,flush=True)
    D=json.loads(Path('released-u-ratio-primes.json').read_text())
    Z={}
    for E in D:
        rem=run_u(E)
        if rem:Z[E['r']]=rem
    print('total tested',len(D),'continued',len(OUT),'scope remainder',len(Z),
          sum(map(len,Z.values())),'by subset size',dict(Counter(len(a['primes']) for v in Z.values() for a in v)),flush=True)
    Path('released-u-batch-unhandled.json').write_text(json.dumps(Z,separators=(',',':'))+'\n')
    Path('released-u-batch-bodies.json').write_text(json.dumps(OUT,separators=(',',':'))+'\n')
