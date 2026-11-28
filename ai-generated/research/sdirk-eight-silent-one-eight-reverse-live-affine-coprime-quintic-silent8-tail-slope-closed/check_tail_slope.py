from s_cut import *
from tail_project import project
from actual_fifth import attempt
from time import monotonic

def check(front):
    R,co,tc,sc,gs=model(front)
    Z=project(front)
    C=nmod_mpoly_ctx.get(('gamma','r','s'),p,ordering='lex')
    mk=lambda a:mpx(a,p,T0,U0,C)
    gamma=univ(mk(Z),p)
    assert gamma.degree()==19
    want=[2,7,10] if front=='star' else [1,4,14]
    assert sorted((q.degree(),e) for q,e in factors(gamma))==[(j,1) for j in want]
    a0,a1,*_=map(mk,co)
    n0,n1,jx,jc=map(mk,tc)
    S0,J,Q0,Q1=map(mk,sc)
    A,B,a,b,ha,hb,m,Delta,H4,x,c,k,la,lb=map(mk,gs)
    seen=Counter()
    for f,e0 in factors(gamma):
        K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)([int(x) for x in f.coeffs()]),var='g')
        W=fq_default_poly_ctx(K); g=K.gen(); z=K(0)
        at0=lambda A:read(K,W,A,1,g,z,z)[0]
        assert all(at0(P)!=0 for P in (a1,la,lb,Delta))
        r=-at0(a0)/at0(a1)
        assert read(K,W,n0,1,g,z,z)(r)==read(K,W,n1,1,g,z,z)(r)==0
        rds=lambda A:read(K,W,A,2,g,r,z)
        sa,sb,aa,ab,haa,hbb,dd,cc,xx,kk=[at0(A) for A in (A,B,a,b,ha,hb,Delta,c,x,k)]
        q0,q1,s0,j0,hh=map(rds,(Q0,Q1,S0,J,H4))
        assert all(r!=v for v in (aa,ab,cc,xx,2*cc-xx))
        assert q1.degree()==q0.degree()==3 and q0.gcd(q1)==1
        E,V,U,w,X,units=s_cut(K,W,g,r,aa,ab,haa,hbb,dd,hh,xx,cc,kk,s0,j0,q0,q1)
        assert units and not w and E.degree()==10 and U.degree()==6
        assert U.gcd(V)==U.gcd(X)==U.gcd(q1)==1
        for f1,e1 in factors(U):
            K1,W1,inj,s=extend(K,W,f1)
            gg,rr,sa0,sb0,h0a,h0b,D0,c0,x0=map(inj,(g,r,sa,sb,haa,hbb,dd,cc,xx))
            values=[W1([inj(y) for y in P.coeffs()]) for P in (q0,q1,s0,j0,hh)]
            Q0p,Q1p,S0p,Jp,H=values
            Span=Q1p(s)*S0p-Q0p(s)*Jp
            Pp=(W1.gen()-rr)**2*W1([mod(z,p) for z in L4])
            assert Span.degree()==5
            ans=attempt(K1,W1,gg,sa0,sb0,h0a,h0b,H,x0,c0,rr,s,Q1p(s)*D0,Span,Pp,T0,front)
            seen[ans]+=1
            assert ans==('degree5',0,3,3)
    print(front,'full gamma factors',want,';',sum(seen.values()),
          'complete degree-six s fields excluded by the genuine missing cubic and literal fifth cubics',flush=True)
    return sum(seen.values())

if __name__=='__main__':
    from flint import fmpz
    assert fmpz(p).is_prime() and (2*T0*T0-1)%p==0 and 4*T0%p!=0
    H=P([2,-1,-4,1])
    assert [(f.degree(),e) for f,e in H.factor()[1]]==[(3,1)]
    H0=nmod_poly([2,-1%p,-4%p,1],p)
    assert H0(U0)==0 and H0.derivative()(U0)!=0
    ts=monotonic()
    assert [check(front) for front in ('star','arithmetic')]==[12,9]
    print(f'Actual silent eighth, neither literal Gauss, actual lost tail amplitude coefficient excluded ({monotonic()-ts:.3f}s).')
