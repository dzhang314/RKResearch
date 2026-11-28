"""Exact regular arithmetic actual-sixth ordinary star-eighth exclusion."""
from star8_model import star8,strip
from star8_projection import projected_star8
from check_regular_finite import project,mod2
from regular_model import model,red,g
from verified_head_cache import cached,asg,monic,complete
from head_verified import exact_head,check_locator
from flint import nmod_mpoly_ctx,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from collections import Counter
from functools import reduce
from sys import argv

p=1009
t0=285

def monic_star_det(K,W,g,r,s,y,hs,j0):
    x=K(1)-g
    center=x-g
    X=W.gen()
    a,b=2+2*K(t0),3+4*K(t0)
    H=W(hs)
    h3,h4=hs[3:]
    f0=4*H(x)-2*H(center)-2*g*H.derivative()(center)
    b2=2*g**4*h4
    assert f0==j0 and b2!=0
    sig2=-f0/b2
    E=((X-center)**2-g*g*sig2)
    for c in (g*a,g*b,g*s,g*y,x):E*=X-c
    assert E.degree()==7 and E.leading_coefficient()==1
    A=H(r)
    def I(U,j):
        return sum((U[k]/(k+j+1) for k in range(U.degree()+1)),K(0))
    beta=I(H,0)
    def J(U,j):
        return A*I(U,j)-beta*r**j*U(r)
    J0,J1,J2=[J(E,i) for i in range(3)]
    m4,m5=J(H,4),J(H,5)
    d=(h4*J0,m4-h4*J1)
    f=(-m4+h3*J0+h4*J1,E[6]*m4+m5-h3*J1-h4*J2)
    return d[0]*f[1]-d[1]*f[0]

def replay(R,N,U):
    H0,_,X=project()
    _,A,B,*_=X
    Q,T,S8=projected_star8()
    Qx,_,params,(H,*_),gs=star8()
    assert Q==Qx
    M=nmod_mpoly_ctx.get(("r","gamma","s","y"),p,ordering="lex")
    md=lambda f:mod2(f,p,t0,M)
    r,n,u=map(lambda q:asg(md(q),p),(R,N,U))
    assert r.degree()==3721 and n.degree()==12 and u.degree()==3697
    assert r==n*n*u and n.gcd(u)==1
    b0,b1=map(md,H0)
    qq,tt,bb=map(md,(Q,T,S8))
    assert b0.degrees()==(30,59,0,0) and b1.degrees()==(37,81,0,0)
    assert bb.degrees()==(81,159,0,0) and tt.degrees()[2]==12 and qq.degrees()[2]==2
    assert qq.resultant(tt,2)==bb*md(red(g**16*gs[2]))
    arms=[asg(a.resultant(bb,0),p) for a in (b0,b1)]
    assert [z.degree() for z in arms]==[9033,11696]
    Rm=r.gcd(arms[0]).gcd(arms[1])
    assert Rm.degree()==168
    c=monic(n)
    z,err=divmod(Rm,c*c)
    assert not err and z.degree()==144 and z.gcd(c)==1
    assert sorted((m.degree(),e) for m,e in complete(c))==[(6,1),(6,1)]
    assert sorted((m.degree(),e) for m,e in complete(z))==[
        (1,1),(1,1),(2,1),(2,1),(2,1),(2,1),(4,1),(4,1),(14,1),(38,1),(74,1)]
    print("full gamma degrees 3721/12/3697; star rear auxiliary projections 9033/11696; exact Gauss partition plus 144",flush=True)

    A,B,Lr=map(md,(A,B,gs[5]))
    Q5,P5,G,F,L6,T6,F0,F1,A5,T5=map(md,model()[1])
    Hz=tuple(map(md,H))
    f0=md(params[2])
    pools=(b0,b1,bb,qq,A,B,tt,Lr,Q5,P5,G,F,A5,T5,*Hz,f0)
    seen=Counter()
    for typ,m in [(0,q) for q,_ in complete(c)]+[(1,q) for q,_ in complete(z)]:
        K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)([int(x) for x in m.coeffs()]),var="g")
        W=fq_default_poly_ctx(K);gg=K.gen()
        GP=[gg**j for j in range(max(u.degrees()[1] for u in pools)+1)]
        def readr(P):
            a=[K(0)]*(P.degrees()[0]+1)
            for (i,j,k,l),v in P.to_dict().items():
                assert k==l==0
                a[i]+=int(v)*GP[j]
            return W(a)
        pr=list(map(readr,(b0,b1,bb)))
        d=reduce(lambda a,b:a.gcd(b),pr)
        assert [p.degree() for p in pr]==[30,37,81] and d.degree()==1
        rr=-d[0]/d[1]
        if typ==0:
            assert pr[0].gcd(readr(Lr))==d
            assert reduce(lambda a,b:a.gcd(b),[pr[0]//d,*pr[1:]])==1
            seen[("exact Gauss guard",m.degree())]+=1
            continue
        RP=[rr**i for i in range(max(u.degrees()[0] for u in pools)+1)]
        def reads(P):
            a=[K(0)]*(P.degrees()[2]+1)
            for (i,j,k,l),v in P.to_dict().items():
                assert l==0
                a[k]+=int(v)*GP[j]*RP[i]
            return W(a)
        ps=list(map(reads,(qq,A,B,tt)))
        d=reduce(lambda a,b:a.gcd(b),ps)
        assert [f.degree() for f in ps]==[2,9,7,12] and d.degree()==1
        ss=-d[0]/d[1]
        SP=[ss**i for i in range(max(u.degrees()[2] for u in pools)+1)]
        def ready(P):
            a=[K(0)]*(P.degrees()[3]+1)
            for (i,j,k,l),v in P.to_dict().items():
                a[l]+=int(v)*GP[j]*RP[i]*SP[k]
            return W(a)
        assert not ready(G)
        fx=list(map(ready,(F,Q5,P5,A5,T5)))
        assert [f.degree() for f in fx]==[1,2,2,2,2]
        yy=-fx[0][0]/fx[0][1]
        assert [f(yy)==0 for f in fx]==[True,False,True,False,False]
        delta=monic_star_det(K,W,gg,rr,ss,yy,[ready(h)[0] for h in Hz],ready(f0)[0])
        print("test actual star eighth field degree",m.degree(),"w determinant zero?",delta==0,flush=True)
        assert delta!=0
        seen[("actual fifth and star signed",m.degree())]+=1
    assert seen==Counter({("exact Gauss guard",6):2,
                          ("actual fifth and star signed",1):2,
                          ("actual fifth and star signed",2):4,
                          ("actual fifth and star signed",4):2,
                          ("actual fifth and star signed",14):1,
                          ("actual fifth and star signed",38):1,
                          ("actual fifth and star signed",74):1})
    print("complete star fibers",dict(seen),flush=True)
    print("ordinary star eighth excluded for every actual silence placement in the regular arithmetic-front actual sixth hole",flush=True)

if __name__=="__main__":
    R=cached(argv[1]) if len(argv)>1 else exact_head()[1]
    N,U=check_locator(R)
    replay(R,N,U)
