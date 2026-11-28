"""Reconstruction, non-divisibility, and lead-stable exact guard degrees."""
from pathlib import Path
import sys,argparse
ROOT=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(ROOT/'sdirk-eight-all-dirty-seven-quadratic-both-s-mixed-disjoint-paid-phases'))
from check_paid_phases import *
sys.path.insert(0,str(ROOT/'sdirk-eight-all-dirty-seven-quadratic-both-s-both-two-s-disjoint-hl-residual'))
from places import spec,stable_common

def in3(f):
    return CZ.from_dict({(i,0,0):int(v) for i,v in enumerate(f.coeffs()) if v})
def multiply(K,F,G):
    r=[K.zero]*(len(F)+len(G)-1)
    for i,a in enumerate(F):
        for j,b in enumerate(G):
            r[i+j]=(r[i+j]+a*b)%K.f
    return K.trim(r)
def loc_poly(P,p,h):
    return nmod_poly(
       [int(nmod_poly([int(x.numerator)%p*pow(int(x.denominator)%p,-1,p)%p
                   for x in a.coeffs()],p)(h)) for a in P],p)
def fibre(f,e,rows,masks):
    places={
       (8,1):(1009,305,1,('front',2)),(2,2):(1009,35,0,None),
       (4,2):(1033,579,1,('required_graph',0)),
       (4,19):(997,81,3,('forward_legendre',0)),
       (8,19):(997,384,3,('forward_legendre',0))}
    key=f.total_degree(),e
    p,h,expected,mask=places[key]
    ff=spec(f,p,1,var=0)
    assert isprime(p) and ff.degree()==key[0] and ff(h)==0 and ff.derivative()(h)
    K=Field(f)
    E=[K.trans(A) for A in rows]
    exact_degrees=[len(x)-1 for x in E]
    if key==(2,2):
        assert f==ip((H*H-6*H-6).n) and exact_degrees==[17,95,59]
    rs=[loc_poly(x,p,h) for x in E]
    g=stable_common(rs,exact_degrees)
    assert g is not None and g.degree()==expected
    if mask is not None:
        name,i=mask
        m=K.trans(masks[name][i])
        assert m
        D=[K.one]
        for _ in range(expected):D=multiply(K,D,m)
        for Q in sorted(E,key=len):
            D=K.gcd(D,Q)
            assert D
        assert len(D)-1==expected
    else:
        assert not expected
    print('H degree/exponent',*key,'p/H',p,h,'joint degree',expected,'forced guard',mask,flush=True)
def run(fast):
    rows,masks=regular_paid('A','A3')
    gs=[g for g in sum(masks.values(),[]) if not g.degrees()[2]]
    pure=[g for g in gs if not g.degrees()[1]]
    A,B,C=[strip(rows[0].resultant(x,'b'),gs) for x in rows[1:]]
    assert [z.degrees() for z in (A,B,C)]==[(27,18,0),(127,97,0),(73,61,0)]
    fac=A.factor()[1]
    assert len(fac)==1 and fac[0][1]==1
    P=exact(A,C,fast);assert P.total_degree()==2163
    P=strip(P,pure);assert P.total_degree()==1699
    ff=hu(P).factor()[1]
    assert [(f.degree(),e) for f,e in ff]==[(8,1),(36,1),(433,1),(982,1),
                                           (2,2),(4,2),(4,19),(8,19)]
    p=100003;assert isprime(p)
    q=modular(A,B,p,fast).gcd(modular(B,C,p,fast))
    keep=[(in3(f),e) for f,e in ff if not q%nmod_poly([int(x)%p for x in f.coeffs()],p)]
    assert [(f.total_degree(),e) for f,e in keep]==[(8,1),(2,2),(4,2),(4,19),(8,19)]
    for f,e in keep:fibre(f,e,(A,B,C),masks)
    print('arithmetic front/reverse A3 fully excluded in characteristic zero',flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--fast-library')
    a=p.parse_args()
    run(fast_kernel(a.fast_library) if a.fast_library else None)
