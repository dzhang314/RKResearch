"""Exact characteristic-zero branch cover, including four genuine center fibers."""
from hole4_branches import *
from residue_tools import extend
from actual_fifth import signed_fifth,comp
from flint import fmpq_poly,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from collections import Counter
from time import monotonic

def read(A,K,P,ss,tt,uu,G,v=0,i=5):
    a=[K(0)]*(A.degrees()[i]+1)
    for (j,k,l,m,n,o),q in A.to_dict().items():
        z=mod(q,K.characteristic())*ss**j*tt**k*uu**l*G**m
        if i==4:assert not o
        else:z*=v**n
        a[(n if i==4 else o)]+=z
    return P(a)

PLACES={
    'star':(193,88,{167:(173,134,88),26:(173,134,88)}),
    'arithmetic':(2753,1198,{1941:(2496,1959,636),812:(2521,2136,1285)})
}
def local(front,p,u,t,s):
    M,(H,W),(S,F,V,R,D,Sx,P4,tail),guards,cols,ebf,G=branches(front)
    A,B,m,ha,hb,a,b,q,c,x,k=M.geometry
    N0,N1,den=exact(front)
    assert all(v%p for v in den)
    N=split_h(N0,p,s,t,u)
    N85=split_h(N1,p,s,t,u)
    direct,cap0=projection(front,p,s,t,u)
    assert N.degree()==direct.degree()==cap0[0]==136 and N85.degree()==85
    assert N==direct*((den[0]**4*den[1]**2)%p)
    parts=[split_h(v,p,s,t,u) for v in (*ebf,G)]
    assert [a.degree() for a in parts]==[9,9,9,9,31]
    assert N85==parts[0]*parts[1]**2*parts[2]**2*parts[3]*parts[4]

    C0=Counter()
    for label,piece in enumerate(parts):
        for f,e in factors(piece):
            K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,f.coeffs()))),var='g')
            P=fq_default_poly_ctx(K);G0=K.gen()
            rd=lambda a,i=5:read(a,K,P,K(s),K(t),K(u),G0,K(0),i)
            hh,ww=[rd(v,4) for v in (H,W)]
            if label<4:
                if label==0:
                    center=K(0)
                else:
                    r1,r2=[rd(z,4) for z in cols[label]]
                    assert r1.degree()==1 or r2.degree()==1
                    v=r1 if r1.degree()==1 else r2
                    center=-v[0]/v[1]
                    assert r1(center)==r2(center)==0
                E=P.gen()-center
                hd,rem=divmod(hh,E)
                assert not rem
                assert (hd.degree()==1 or ww.degree()==4)
                assert hd.gcd(ww)==1,(front,p,t,s,label,f.degree(),hd.degree(),ww.degree(),hd.gcd(ww))
                C0[('exact-center',label,f.degree())]+=1
                continue
            assert hh.degree()==2 or ww.degree()==4
            Y=hh.gcd(ww)
            assert Y
            if Y.degree()==0:
                C0['no-profile',f.degree()]+=1
            for fv,ev in factors(Y):
                K1,P1,ip,eta=extend(K,P,fv)
                X=P1.gen();G1=ip(G0)
                rr=lambda w:read(w,K1,P1,K1(s),K1(t),K1(u),G1,eta)
                a0,b0,q0,c0,x0=[rr(w)[0] for w in (a,b,q,c,x)]
                A0,B0,m0,h_a,h_b=[rr(w)[0] for w in (A,B,m,ha,hb)]
                V0,Sx0,P40=[rr(w)[0] for w in (V,Sx,P4)]
                assert all(rr(w)[0]!=0 for w in guards)
                assert V0!=0 and Sx0!=0 and P40!=0 and eta!=0
                assert K1(s)!=A0 and K1(s)!=B0 and A0!=B0
                DD=rr(D);FT=rr(F)
                assert DD.degree()==7 and FT.degree()==1
                E4=(X-a0)*(X-b0)*(X-c0)*(X-x0)
                missing,rem=divmod(DD,E4)
                assert not rem and missing.degree()==3
                DZ=(X-q0)*DD;FZ=(X-q0)*FT
                tap=signed_fifth(K1,P1,G1,eta*P40,V0*Sx0,FZ,DZ,K1(s),A0,B0,m0,h_a,h_b,K1(0))
                assert tap.gcd(comp(missing,G1*X))==1,(front,p,t,s,f.degree(),fv.degree())
                C0['fifth',f.degree(),fv.degree()]+=1
    tot={name:sum(v for k,v in C0.items() if k[0]==name) for name in ('exact-center','no-profile','fifth')}
    print(front,p,u,t,s,'complete center/fifth ledger',tot,sorted(C0.items()),flush=True)
    return tot

def test():
    q2=fmpq_poly([-1,0,2]);q3=fmpq_poly([2,-1,-4,1])
    assert q2.factor()[1]==[(q2,1)] and q3.factor()[1]==[(q3,1)]
    totals={}
    for front,(p,u,signs) in PLACES.items():
        assert fmpz(p).is_prime() and (u**3-4*u*u-u+2)%p==0 and (3*u*u-8*u-1)%p!=0
        o=Counter()
        for t,roots in signs.items():
            assert (2*t*t-1)%p==0 and 4*t%p!=0
            M=setup(front)[0]
            assert set((int(s),m) for s,m in Cub_p(M,p,t,u).roots())==set((s,1) for s in roots)
            for s in roots:o.update(local(front,p,u,t,s))
        totals[front]=dict(o)
    print('full shared ordinary fourth totals',totals,flush=True)

if __name__=='__main__':
    t=monotonic()
    test()
    print('elapsed',monotonic()-t,flush=True)
