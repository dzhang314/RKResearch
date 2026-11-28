"""Exact scalar and modular helpers for the literal Gauss field replay."""
from four_linear import *
from fifth_graph import geometry,cz
from residue_tools import mod,factors
from flint import fmpz,nmod_poly,nmod_mpoly_ctx,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from collections import defaultdict,Counter

def roots(poly,p):return [int(w) for w,m in nmod_poly(poly,p).roots() if m==1]
def sp(F,N,p,t0,u0,g0):
    dd=defaultdict(int)
    for (i,j,k,l,m),v in F.to_dict().items():
        dd[l,m]=(dd[l,m]+mod(v,p)*pow(t0,i,p)*pow(u0,j,p)*pow(g0,k,p))%p
    return N.from_dict(dd)

def raw_det(A,B,C):
    return sum(((A[i]*B[j]-A[j]*B[i])*C[k] for i,j,k in ((0,1,2),(1,2,0),(2,0,1))),A[0]*0)

def uni(A,p):
    assert A.degrees()[0]==0
    dd=A.to_dict()
    return nmod_poly([int(dd.get((0,j),0)) for j in range(A.degrees()[1]+1)],p)

@lru_cache(None)
def geometric():
    D=geometry('star')[1][6]
    d2=cz(D,4,2);d1=cz(D,4,1)
    from fifth_graph import Y
    return tuple(C.from_dict({e[:5]:v for e,v in F.to_dict().items()}) for F in (d2,d1))
