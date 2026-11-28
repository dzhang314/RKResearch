"""Last mixed-disjoint phase: nominal support, fields, and exact guard powers."""
from pathlib import Path
import sys,json,argparse
ROOT=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(ROOT/'sdirk-eight-all-dirty-seven-quadratic-both-s-mixed-disjoint-arithmetic-a3'))
from check_a3 import *

def fibre(f,e,rows,guard,pure):
    sites={
       (8,1):(1009,305,1,('front',2)),(2,3):(1009,35,0,None),
       (4,2):(1033,579,1,('required_graph',0)),
       (4,36):(997,81,6,('forward_legendre',0)),
       (8,36):(997,384,6,('forward_legendre',0))}
    key=f.total_degree(),e
    p,h,d,mask=sites[key]
    ff=spec(f,p,1,var=0)
    assert isprime(p) and ff.degree()==key[0] and ff(h)==0 and ff.derivative()(h)
    K=Field(f)
    assert all(K.trans(z) for z in pure)
    E=[K.trans(x) for x in rows]
    degrees=[len(q)-1 for q in E]
    g=stable_common([loc_poly(x,p,h) for x in E],degrees)
    assert g is not None and g.degree()==d
    if mask is None:
        # Simultaneous nominal leading loss implies all three pair
        # resultants vanish in this exact field, not actual common roots.
        assert key==(2,3) and f==ip((H*H-6*H-6).n) and degrees==[35,58,70]
        assert all(x<r.degrees()[1] for x,r in zip(degrees,rows,strict=True))
    else:
        g0,i=mask
        m=K.trans(guard[g0][i])
        assert m
        derivative=[j*c for j,c in enumerate(m) if j]
        rad,rr=K.divrem(m,K.gcd(m,derivative))
        assert rad and not rr
        root=K.joint([rad,*E])
        assert len(root)==2
        Q=[K.one]
        for _ in range(d):Q=multiply(K,Q,root)
        assert len(Q)-1==d and all(not K.divrem(r,Q)[1] for r in E)
    print('field H',key,'p,H',p,h,'degree bound',d,'exact guard',mask,flush=True)

def run_a2(fast,fields_only=False):
    rows,masks=regular_paid('A','A2')
    vs=[x for x in sum(masks.values(),[]) if not x.degrees()[2]]
    pure=[x for x in vs if not x.degrees()[1]]
    A,B,C=[strip(rows[0].resultant(z,'b'),vs) for z in rows[1:]]
    assert [z.degrees() for z in (A,B,C)]==[(54,36,0),(73,61,0),(78,72,0)]
    fac=A.factor()[1]
    assert len(fac)==1 and fac[0][1]==1
    p=100003;assert isprime(p)
    q=modular(A,C,p,fast).gcd(modular(B,C,p,fast))

    receipts=json.loads(Path(__file__).with_name('field_receipt.json').read_text())
    jj={tuple(map(int,k.split(','))):fmpz_poly(v) for k,v in receipts.items()}
    assert set(jj)=={(8,1),(4,2),(2,3),(4,36),(8,36)} and len(set(map(str,jj.values())))==5
    for (d,e),f in jj.items():
        assert f.degree()==d
        _c,ds=f.factor()
        assert ds==[(f,1)] and _c==1
        assert not q%nmod_poly([int(z)%p for z in f.coeffs()],p)

    if not fields_only:
        P=exact(A,B,fast);assert P.total_degree()==4332
        P=strip(P,pure);assert P.total_degree()==3412
        ff=hu(P).factor()[1]
        assert [(f.degree(),e) for f,e in ff]==[(8,1),(940,1),(2018,1),(4,2),(2,3),(4,36),(8,36)]
        keep={}
        for f,e in ff:
            z=nmod_poly([int(c)%p for c in f.coeffs()],p)
            assert z
            if not q%z:keep[f.degree(),e]=f
        assert keep==jj
        print('exact univariate support and all non-divisibility checks green',flush=True)
    for (d,e),f in jj.items():fibre(in3(f),e,(A,B,C),masks,pure)
    print('fields-only checks completed' if fields_only else
          'arithmetic/reverse-A2 complete exclusion over characteristic zero',flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--fast-library')
    p.add_argument('--fields-only',action='store_true')
    a=p.parse_args()
    run_a2(fast_kernel(a.fast_library) if a.fast_library else None,a.fields_only)
