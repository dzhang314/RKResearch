"""Exact guard and genuine simultaneous leading loss of the small gamma head."""
from first5_model import model,coeff,red,g,zero,one,inv_t
from first5_projection import divide,project,mod2
from rear_poly import rear
from exact_gamma import exact_gamma,as_gamma
from flint import nmod_mpoly_ctx
from functools import lru_cache

def canon(A):
    return red(A*inv_t(coeff(A,2,A.degrees()[2])))

def rem(A,B):
    n=B.degrees()[2]
    W=inv_t(coeff(B,2,n))
    while A and A.degrees()[2]>=n:
        k=A.degrees()[2]
        d=red(coeff(A,2,k)*W)*g**(k-n)
        A=red(A-d*B)
        assert not A or A.degrees()[2]<k
    return A

def gcd(A,B):
    assert A.degrees()[1]==B.degrees()[1]==0
    while B:
        A,B=B,rem(A,B)
    return canon(A)

@lru_cache(None)
def partition():
    gamma,R=exact_gamma()
    S,_,_=project()
    B,*_=rear()
    La,Lb=coeff(S,1,30),coeff(B,1,15)
    L=gcd(La,Lb)
    print('exact r leading degrees in gamma',La.degrees()[2],Lb.degrees()[2],
          'gcd',L.degrees()[2],flush=True)
    print('lc common',L,flush=True)
    nb=model()[2][2]
    p,t=1009,285
    ctx=nmod_mpoly_ctx.get(('r','gamma','s','y'),p,ordering='lex')
    md=lambda q:as_gamma(mod2(q,p,t,ctx),p,q.degrees()[2])
    print('reduced multiplicities against nb and leading gcd',R.gcd(md(nb)**18).degree(),R.gcd(md(L)).degree(),flush=True)
    g0=divide(gamma,red(nb**18))
    assert g0.degrees()[2]==1293
    assert L.degrees()==(1,0,3,0,0) or L.degrees()==(0,0,3,0,0)
    SL=divide(La,L); BL=divide(Lb,L)
    Z=divide(g0,L)
    assert Z.degrees()[2]==1290 and red(red(nb**18)*L*Z)==gamma
    nbm,lm,zm=map(md,(nb,L,Z))
    assert [u.degree() for u in (nbm,lm,zm)]==[4,3,1290] and R==nbm**18*lm*zm
    assert nbm.gcd(lm*zm)==1 and lm.gcd(zm)==1
    assert md(SL) and md(BL) and R[0]!=0
    print('exact gamma degree1365 = true n_beta^(18) degree72 + retained leading locus3 + regular1290',flush=True)
    return L,Z,lm,zm

if __name__=='__main__':
    partition()
