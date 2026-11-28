from star_model import *
from flint import nmod_mpoly_ctx,nmod_poly
from itertools import combinations
p=1031;t0=279;u0=316
assert (2*t0*t0-1)%p==(u0**3-4*u0*u0-u0+2)%p==0
N=nmod_mpoly_ctx.get(('r','g'),p)
rr,gg=N.gens()
def spec(A):
    z={}
    for (ti,ui,gi,ri,xi),v in A.to_dict().items():
        assert not xi
        e=(ri,gi)
        z[e]=(z.get(e,0)+int(v.numerator)*pow(int(v.denominator),-1,p)*pow(t0,ti,p)*pow(u0,ui,p))%p
    return N.from_dict(z)
def uni(A):
    assert A and A.degrees()[0]==0
    ls=[0]*(A.degrees()[1]+1)
    for (i,j),v in A.to_dict().items():ls[j]=int(v)
    return nmod_poly(ls,p)
def reads(A,K,W,g):
    aa=[K(0)]*(A.degrees()[0]+1)
    for (i,j),q in A.to_dict().items():aa[i]+=int(q)*g**j
    return W(aa)
def v0(A,K,W,g):
    return reads(A,K,W,g)[0]
def factors(P):
    a,f=P.factor();v=P**0*a
    for z,e in f:v*=z**e
    assert v==P
    return f
