from regular import *
from zero_fifth import mod,factors
from flint import nmod_poly,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx,fmpz
from collections import Counter

def read(A,K,W,t0,u0,g0,r0,i):
    q=[K(0)]*(A.degrees()[i]+1)
    for es,v in A.to_dict().items():
        j,k,l,m,n=es
        sc=mod(v,K.characteristic())*t0**j*u0**k*g0**l
        if i==4: sc*=r0**m
        else: assert i==3 and not n
        q[es[i]]+=sc
    return W(q)
def extend(K,W,P):
    if P.degree()==1:return K,W,lambda x:x,-P[0]/P[1]
    p=K.characteristic();n=K.degree();m=P.degree()
    V=fmpz_mod_poly_ctx(p).random_element(degree=n*m,monic=True,irreducible=True)
    B=fq_default_ctx(modulus=V,var='x');U=fq_default_poly_ctx(B)
    vv=U(list(map(int,K.modulus().coeffs()))).roots(multiplicities=False)
    assert len(vv)==n
    k=vv[0]
    def emb(x):return U(list(map(int,x.to_list())))(k)
    ww=U([emb(c) for c in P.coeffs()]).roots(multiplicities=False)
    assert len(ww)==m
    return B,U,emb,ww[0]
def check(R,p,t0,u0):
    H,J,M4,M5,T=R
    dc=gates()[1][4]
    f0=pure_rat(dc)
    F=nmod_poly([mod(q,p) for q in f0.coeffs()],p)
    assert F.degree()==4
    v=Counter()
    for G,e in factors(F):
        K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,G.coeffs()))),var='g')
        W=fq_default_poly_ctx(K);G0=K.gen()
        h0=read(T,K,W,K(t0),K(u0),G0,K(0),3)
        if h0.degree()!=3:
            v['terminal drop',G.degree(),h0.degree()]+=1
            continue
        for D,e in factors(h0):
            L,U,ip,r0=extend(K,W,D)
            s0=ip(G0)
            O=[read(a,L,U,L(t0),L(u0),s0,r0,4) for a in (H,J,M4,M5)]
            if not any(x.degree()==y.degrees()[4] for x,y in zip(O,(H,J,M4,M5))):
                v['all s leading drop',G.degree(),D.degree(),tuple(z.degree() for z in O)]+=1
                continue
            d=O[0]
            for x in O[1:]:d=d.gcd(x)
            if d.degree()>0:print('nontrivial:',G.degree(),D.degree(),d,flush=True)
            v['joint',G.degree(),D.degree(),d.degree()]+=1
    print(p,t0,u0,'d2 factors',[(f.degree(),m) for f,m in factors(F)],'fiber ledger',v,flush=True)
    return v

if __name__=='__main__':
    ts=monotonic()
    p,t0,u0=1031,752,316
    assert fmpz(p).is_prime() and (2*t0*t0-1)%p==0 and 4*t0%p!=0
    assert (u0**3-4*u0*u0-u0+2)%p==0 and (3*u0*u0-8*u0-1)%p!=0
    assert P([-1,0,2]).factor()[1]==[(P([-1,0,2]),1)]
    assert P([2,-1,-4,1]).factor()[1]==[(P([2,-1,-4,1]),1)]
    R,*_=regular()
    assert check(R,p,t0,u0)==Counter({('joint',1,3,0):2,('joint',2,1,0):1,('joint',2,2,0):1})
    print(f'Actual noncubic star fifth, actual silent eighth, d2=0 exclusion complete ({monotonic()-ts:.3f}s).')
