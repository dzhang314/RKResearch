"""Degree-preserving projection probe in a chosen residue field."""
from loss_model import *
from residue_tools import mod,factors
from flint import nmod_mpoly_ctx,nmod_poly, fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from collections import defaultdict

def sp(A,C,p,t0,u0):
    d=defaultdict(int)
    for (i,j,k,l,m),v in A.to_dict().items():
        d[l,m,k]=(d[l,m,k]+mod(Q(v),p)*pow(t0,i,p)*pow(u0,j,p))%p
    return C.from_dict(d)
def uni(A,p):
    assert A.degrees()[:2]==(0,0)
    D=A.to_dict()
    return nmod_poly([int(D.get((0,0,i),0)) for i in range(A.degrees()[2]+1)],p)
def wc(A,k,l):return max(g-k*r-l*s for _,_,g,r,s in A.to_dict())
def degree_cap(A,B,W):
    ss,tt=A.degrees()[4],B.degrees()[4]
    v=tt*A.degrees()[3]+ss*B.degrees()[3];w=W.degrees()[3]
    return min((w*(tt*wc(A,k,l)+ss*wc(B,k,l)+l*ss*tt)+v*(wc(W,k,0)+k*w),k,l)
               for k in range(-30,31) for l in range(-10,11))
@lru_cache(None)
def exact_quiet(front,p,t,u):
    pols,_=setup(front)
    W,H,L,K=pols
    C=nmod_mpoly_ctx.get(('v','s','g'),p)
    W,H,L,K=[sp(f,C,p,t,u) for f in (W,H,L,K)]
    assert [pol.degrees()[:2] for pol in (W,H,L,K)]==[(2,0),(1,3),(2,4),(2,4)]
    M=[h.resultant(k,1) for h,k in ((H,K),(L,K),(H,L))]
    def post(B,m):
        h=B.resultant(W,0)
        assert B.degrees()[0]<=m
        if B.degrees()[0]<m:
            V=C.from_dict({(0,0,j):v for (i,k,j),v in W.to_dict().items() if i==2})
            h*=V**(m-B.degrees()[0])
        return uni(h,p)
    N=[post(B,m) for B,m in zip(M,(10,16,10))]
    assert N[0].degree()==518 and degree_cap(pols[1],pols[3],pols[0])[0]==518
    assert M[0].degrees()[0]==10 and M[1].degrees()[0]==16
    return N
