"""Exact rank loss: two linear lanes in the actual quartic coefficient theta."""
from mixed_model import *
from residue_tools import mod,factors
from flint import nmod_poly

@lru_cache(None)
def lost(front):
    (A,B,ha,hb,a,b,c,x,d,k,H4),(S,E2,U,sa,sb,sc,sx),(alpha,beta,Z)=setup(front)
    Z0=quot_any(Z,red(x-c));assert Z0
    a0,a1=[coeff(alpha,3,i) for i in (0,1)]
    z0,z1=[coeff(Z0,3,i) for i in (0,1)]
    G=red(a1*z0-a0*z1)
    L=G
    ex=[]
    for v in (g,x-a,x-b,c-a,c-b):
        j=0
        while L:
            Q0,R0=divr(L,v,2)
            if R0:break
            L=Q0;j+=1
        ex.append(j)
    assert G.degrees()[2]==11 and ex==[0,1,1,1,1] and L.degrees()[2]==7
    assert gcdg(a1,z1)==one
    assert red(L*(x-a)*(x-b)*(c-a)*(c-b))==G
    print(front,'alpha, beta, Z exact degrees' ,[a.degrees()[2:] for a in (alpha,beta,Z)],
          'loss raw gamma',G.degrees()[2],'source guards',ex,'retained',L.degrees()[2],flush=True)
    print(front,'total coefficient loss gcd degrees',
          [gcdg(a1,z1).degrees()[2],gcdg(gcdg(a1,z1),gcdg(a0,z0)).degrees()[2]],flush=True)
    return L,(a0,a1,z0,z1)
def uni(F,p,t0,u0):
    D=[0]*(F.degrees()[2]+1)
    for (i,j,k,a,b),v in F.to_dict().items():
        assert not (a or b)
        D[k]=(D[k]+mod(Q(v),p)*pow(t0,i,p)*pow(u0,j,p))%p
    return nmod_poly(D,p)
