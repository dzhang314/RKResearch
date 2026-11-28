"""Exact diagonal and degree-preserving finite projection, no reduced guard removal."""
from noncubic_model import *
from residue_tools import mod,factors
from flint import nmod_mpoly_ctx,nmod_poly,fmpz_mpoly_ctx
from collections import defaultdict
from math import lcm

def mr(F,C,p,t0,u0):
    dd=defaultdict(int)
    for (i,j,k,l,m),v in F.to_dict().items():
        assert not l
        dd[m,k]=(dd[m,k]+mod(v,p)*pow(t0,i,p)*pow(u0,j,p))%p
    return C.from_dict(dd)
def uni(F,p):
    assert F.degrees()[0]==0
    z=F.to_dict()
    return nmod_poly([int(z.get((0,k),0)) for k in range(F.degrees()[1]+1)],p)

def zint(F,Z):
    z=F.to_dict();den=lcm(*(int(v.denominator) for v in z.values()))
    return Z.from_dict({(i,j,k,m):int((v*den).numerator) for (i,j,k,_,m),v in z.items()}),den

@lru_cache(None)
def exact():
    M,D,_=new()
    Z=fmpz_mpoly_ctx.get(('t','u','g','s'),ordering='lex')
    A,a=zint(M,Z);B,b=zint(D,Z)
    print('run exact scalar resultant; native fmpz multivariate available',hasattr(A,'resultant'),flush=True)
    F=A.resultant(B,3)
    mat=C.from_dict({(i,j,k,0,l):int(q) for (i,j,k,l),q in F.to_dict().items()})
    D=red(mat)
    assert F.degrees()==(6,12,160,0) and D.degrees()==(0,2,160,0,0)
    print('exact raw/source resultant max degrees',F.degrees(),D.degrees(),'terms',len(D.to_dict()),flush=True)
    return D,(a,b)
