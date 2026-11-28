"""Exact univariate pairs, independent modular divisibility gate, exact fibres."""
from projection_paid import *
import argparse
from sympy import isprime
from flint import fmpz_poly,nmod_poly,fmpz_mpoly_ctx
sys.path.insert(0,str(ROOT/'sdirk-eight-all-dirty-seven-quadratic-both-s-both-two-s-disjoint-hl-residual'))
from field_fmpq import Field
sys.path.insert(0,str(ROOT/'sdirk-eight-all-dirty-seven-quadratic-last-rear-disjoint-final'))
from guarded_crt import data,fast_kernel,resultant,direct_residue
C2=fmpz_mpoly_ctx.get(('H','d'),'lex')
def to2(P):
    assert not P.degrees()[2]
    return C2.from_dict({(i,j):v for (i,j,k),v in P.to_dict().items()})
def bound(P,Q):
    return P.degrees()[0]*Q.degrees()[1]+Q.degrees()[0]*P.degrees()[1]
def exact(P,Q,fast):
    v=resultant(to2(P),to2(Q),fast)
    return CZ.from_dict({(i,j,0):int(c) for (i,j),c in v.to_dict().items()})
def modular(P,Q,p,fast):
    P2,Q2=to2(P),to2(Q)
    A,B=data(P2),data(Q2)
    assert all(any(j%p for j in a[2][-a[0]-1:]) for a in (A,B))
    z=direct_residue(P2,Q2,p,bound(P,Q)+1) if fast is None else fast(A,B,p,bound(P,Q)+1)
    return nmod_poly(z,p)
def hu(P,p=None):
    a=[0]*(P.degrees()[0]+1)
    for (i,j,k),v in P.to_dict().items():
        assert not (j or k)
        a[i]=int(v)
    return fmpz_poly(a) if p is None else nmod_poly([v%p for v in a],p)
def lift(R,fields,masks):
    for (f,e),(d,e0,grade,which) in fields:
        assert (f.total_degree(),e)==(d,e0)
        K=Field(f)
        G=K.joint([K.trans(x) for x in R])
        assert G and len(G)-1==grade
        if which is not None:
            key,j=which
            S=K.trans(masks[key][j])
            assert S and len(K.discard(G,S))==1
        else:
            assert len(G)==1
        print('field degree',d,'mult',e,'gcd',grade,'rejected by',which,flush=True)

def main(front,rear,fast):
    R,masks=regular_paid(front,rear)
    gs=[z for z in sum(masks.values(),[]) if not z.degrees()[2]]
    pure=[z for z in gs if not z.degrees()[1]]
    A,B,C=[strip(R[0].resultant(z,'b'),gs) for z in R[1:]]
    onLp=('forward_legendre',0)
    fs=A.factor()[1]
    if (front,rear)==('A','S'):
        assert [z.degrees() for z in (A,B,C)]==[(36,24,0),(73,61,0),(69,60,0)]
        assert [(a.degrees(),e) for a,e in fs]==[((9,6,0),1),((9,6,0),3)]
        for a,e in fs:
            x,y=[strip(a.resultant(row,'a'),pure) for row in (B,C)]
            assert [z.total_degree() for z in (x,y)]==[571,564]
            ff=x.gcd(y).factor()[1]
            profile=([(1,2,1,('front',5))] if e==1 else [])+[(4,6,1,onLp),(8,6,1,onLp)]
            lift([a,B,C],zip(ff,profile,strict=True),masks)
    else:
        assert (front,rear)==('S','A2')
        assert [z.degrees() for z in (A,B,C)]==[(54,18,0),(67,19,0),(74,27,0)]
        assert len(fs)==1 and fs[0][1]==1
        H0=exact(A,B,fast)
        assert H0.total_degree()==1527
        H0=strip(H0,pure)
        assert H0.total_degree()==1057
        ff=[(CZ.from_dict({(i,0,0):int(c) for i,c in enumerate(f.coeffs()) if c}),m)
            for f,m in hu(H0).factor()[1]]
        assert [(f.total_degree(),e) for f,e in ff]==[(290,1),(641,1),(2,3),(4,30)]
        p=100003;assert isprime(p)
        q=modular(A,C,p,fast).gcd(modular(B,C,p,fast))
        keep=[]
        for f,e in ff:
            z=hu(f,p)
            assert z
            if not q%z:keep.append((f,e))
        assert [(f.total_degree(),e) for f,e in keep]==[(2,3),(4,30)]
        lift([A,B,C],zip(keep,[(2,3,0,None),(4,30,5,onLp)],strict=True),masks)
    print('whole regular phase excluded',front,rear,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--phase',choices=['AS','SA2'])
    p.add_argument('--fast-library')
    a=p.parse_args()
    fast=fast_kernel(a.fast_library) if a.fast_library else None
    for f,r in [('A','S'),('S','A2')]:
        if a.phase is None or a.phase==f+r:main(f,r,fast)
