"""Exact parent reconstruction, all genuine gamma/v/s fields, actual signed fifth."""
from exact_loss import *
from residue_projection import exact_quiet
from residue_tools import factors,read,extend
from actual_fifth import signed_fifth,comp
from flint import fmpz,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx,fmpq_poly
from collections import Counter

def local(front,p,t,u):
    (W,H,L,K),(S,F,V,R,D,KK)=setup(front)
    A,B,m,ha,hb,a,b,c,x,d,k,H4=anchors(front)
    _,_,_,(J0,J1,J2)=head(front)
    guards=(g,x-a,x-b,c-a,c-b,J0,J2,*[at(S,4,z) for z in (a,b,c,x)])
    T0=original(front)
    Gamma=split_p(T0,p,t,u)
    assert Gamma.degree()==T0.degrees()[2]
    P0=exact_quiet(front,p,t,u)
    cand=Gamma.gcd(P0[1]).gcd(P0[2])
    assert cand.degree()==125
    count=Counter()
    for f,fe in factors(cand):
        F0=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,f.coeffs()))),var='g')
        P=fq_default_poly_ctx(F0);G=F0.gen()
        base=lambda pol,i=4,v=0:read(pol,F0,P,F0(t),F0(u),G,F0(v),i)
        assert all(base(pol)[0]!=0 for pol in guards)
        thermal=base(W,3)
        assert thermal.degree()==2
        for q,qe in factors(thermal):
            K1,P1,inj,v=extend(F0,P,q)
            def rd(pol):
                v0=P1(0)
                for i in range(pol.degrees()[3],-1,-1):
                    z=base(coeff(pol,3,i))
                    v0=v*v0+P1([inj(a) for a in z.coeffs()])
                return v0
            hh,ll,kk=map(rd,(H,L,K))
            assert hh.degree()==3 or ll.degree()==4 or kk.degree()==4
            ss=hh.gcd(ll).gcd(kk)
            assert ss
            if ss.degree()==0:
                count['no-fourth',f.degree(),q.degree()]+=1
                continue
            for ff,e in factors(ss):
                K2,P2,inj2,s0=extend(K1,P1,ff)
                vals=[inj2(rd(pol)[0]) for pol in (g,J2,V,A,B,m,ha,hb,a,b,c,x)]
                gg,eta0,V0,A0,B0,m0,h0,h1,a0,b0,c0,x0=vals
                assert gg!=0 and eta0!=0 and V0!=0
                assert s0!=A0 and s0!=B0 and A0!=B0
                H4p=P2([inj2(z) for z in rd(H4).coeffs()])
                h4=H4p(s0)
                D0=P2([inj2(z) for z in rd(D).coeffs()])
                T=P2([inj2(z) for z in rd(F).coeffs()])
                assert D0.degree()==8
                X=P2.gen()
                ordinary=(a0,b0,c0,x0,gg*s0)
                E5=P2(1)
                for z in ordinary:E5*=X-z
                J,rem=divmod(D0,E5)
                assert not rem and J.degree()==3
                Z=signed_fifth(K2,P2,gg,eta0,V0,T,D0,s0,A0,B0,m0,h0,h1,h4)
                assert comp(J,gg*X).gcd(Z)==1,(front,t,f.degree(),q.degree(),ff.degree())
                count['fifth',f.degree(),q.degree(),ff.degree()]+=1
    print(front,t,'complete tail-loss component ledger',count,flush=True)
    return count

if __name__=='__main__':
    now=monotonic()
    p=1031;u=316
    assert fmpz(p).is_prime()
    assert fmpq_poly([-2,0,1]).factor()[1]==[(fmpq_poly([-2,0,1]),1)]
    assert fmpq_poly([2,-1,-4,1]).factor()[1]==[(fmpq_poly([2,-1,-4,1]),1)]
    assert (u**3-4*u*u-u+2)%p==0 and (3*u*u-8*u-1)%p!=0
    for f in ('star','arithmetic'):
        for t in (279,752):
            assert (2*t*t-1)%p==0 and 4*t%p!=0
            local(f,p,t,u)
    print('full actual tail-loss exclusion elapsed',monotonic()-now,flush=True)
