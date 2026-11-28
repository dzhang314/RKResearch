from model import *
from flint import nmod_poly,nmod_mpoly_ctx,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx

p,T0,U0=1031,279,316

def mod(q,p):q=Q(q);return int(q.p)*pow(int(q.q),-1,p)%p

def factors(P):
    a,f=P.factor()
    z=P**0*a
    for v,k in f:z*=v**k
    assert z==P
    return f

def md(X,p,T,U,C):
    d={}
    for (i,j,k,r,s),v in X.to_dict().items():
        a=(k,r,s)
        d[a]=(d.get(a,0)+mod(v,p)*pow(T,i,p)*pow(U,j,p))%p
    return C.from_dict(d)

def read(K,W,P,n,*a):
    v=[K(0)]*(P.degrees()[n]+1)
    for e,b in P.to_dict().items():
        q=K(int(b))
        for i,j in enumerate(e):
            if i!=n:q*=a[i]**j
        v[e[n]]+=q
    return W(v)
