"""Actual arithmetic eighth: complete local flow, no large rear outer resultant."""
from regular_model import model,red,Kcoeff,zero,r as root_r
from check_regular_finite import project,mod2
from verified_head_cache import cached,asg,monic,complete
from head_verified import exact_head,check_locator
from head_extra import extra
from flint import nmod_mpoly_ctx,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from collections import Counter
from functools import reduce
from sys import argv

p=1009
t0=285

def det(A,B):return A[0]*B[1]-A[1]*B[0]

def late(K,W,g,r,s,y,cs):
    x=K(1)-g
    U=W.gen()
    H=W(cs)
    h3,h4=cs[3:]
    c,d=x-g*U,x-2*g*U
    k=1+2*U-U*U
    J=2+3*U-12*U*U+4*U**3
    Z=-2+U+4*U*U-U**3
    rear,m=divmod(Z*H(d)+2*J*H(c)-k*J*H(x),U**2)
    assert not m and rear.degree()==5
    assert rear.leading_coefficient()==-8*g**4*h4
    a,b=2+2*K(t0),3+4*K(t0)
    N=W(1)
    for w in (g*a,g*b,g*s,g*y):N*=U-w
    D=N*(U-x)
    E=[W(0) for _ in range(8)]
    pp=(c*d,-c-d,W(1))
    for i in range(6):
        for j in range(3):E[i+j]+=D[i]*pp[j]
    assert E[7]==1
    beta=sum((H[j]/(j+1) for j in range(5)),K(0))
    Hr=H(r)
    def mom(xs,j):
        return sum((u/(i+j+1) for i,u in enumerate(xs)),W(0))
    ms=[mom(cs,j)-beta*r**j for j in (4,5)]
    edr=sum((w*r**i for i,w in enumerate(E)),W(0))
    Is=[mom(E,j) for j in range(3)]
    Js=[Hr*Is[j]-beta*r**j*edr for j in range(3)]
    def rows(i,m4,m5):
        j0,j1,j2=i
        return ((h4*j0,m4-h4*j1),
                (-m4+h3*j0+h4*j1,E[6]*m4+m5-h3*j1-h4*j2))
    D0,D1=rows(Js,Hr*ms[0],Hr*ms[1])
    V0,V1=rows(Is,*ms)
    m=(W(1),W(-r))
    Xi=Hr*det(V0,V1)-beta*edr*(h4*det(m,V1)+(h3+h4*r)*det(V0,m))
    assert det(D0,D1)==Hr*Xi
    tail=( -k*N(c)-2*N(x), k*N(c)*c+2*N(x)*x)
    ds=[Xi,det(D0,tail),det(D1,tail)]
    assert [a.degree() for a in ds]==[4,9,9]
    out=reduce(lambda a,b:a.gcd(b),[rear,*ds])
    assert out==1
    print("arith chosen-y H(r) unit?",Hr!=0,
          "signed/terminal degrees",[w.degree() for w in ds],
          "actual normalized-u common gcd degree",out.degree(),flush=True)
    return out

def local(R,N,U):
    (S0,S1),_,extras=project()
    Q,A,B,*_=extras
    Q0,C,SX=extra()
    assert Q==Q0
    H=tuple(red(model()[2][2]*a+model()[2][3]*b)
            for a,b in zip((1,-20,90,-140,70),Kcoeff(root_r)+[zero]))
    V=nmod_mpoly_ctx.get(("r","gamma","s","y"),p)
    mod=lambda z:mod2(z,p,t0,V)
    q,d,x,a,b=map(mod,(Q,C,SX,S0,S1))
    assert q.degrees()[2]==2 and d.degrees()[2]==8 and x.degrees()==(43,81,0,0)
    gs=model()[2]
    G,na,nb,Lr=gs[0],gs[2],gs[3],gs[5]
    assert q.resultant(d,2)==x*mod(red(G**12*na*nb**2))
    r,n,u=map(lambda t:asg(mod(t),p),(R,N,U))
    assert [f.degree() for f in (r,n,u)]==[3721,12,3697] and r==n*n*u and n.gcd(u)==1
    arms=[asg(z.resultant(x,0),p) for z in (a,b)]
    assert [arm.degree() for arm in arms]==[4690,5932]
    h=r.gcd(arms[0]).gcd(arms[1]);n=monic(n);seq,err=divmod(h,n*n)
    assert not err and h.degree()==559 and seq.degree()==535 and seq.gcd(n)==1
    assert sorted((u.degree(),e) for u,e in complete(n))==[(6,1),(6,1)]
    assert sorted((u.degree(),e) for u,e in complete(seq))==[
        (1,1),(1,1),(1,1),(2,1),(2,1),(3,1),(243,1),(282,1)]
    Q5,P5,G,F,L6,T6,F0,F1,A5,T5=map(mod,model()[1])
    A,B,Lr=map(mod,(A,B,Lr))
    H=list(map(mod,H))
    fs=(a,b,x,q,A,B,d,Lr,Q5,P5,G,F,L6,T6,F0,F1,A5,T5,*H)
    seen=Counter()
    s_degrees=Counter()
    for typ,m in [(0,z) for z,e in complete(n)]+[(1,z) for z,e in complete(seq)]:
        K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(
            [int(v) for v in m.coeffs()]),var="g")
        W=fq_default_poly_ctx(K);gg=K.gen()
        gp=[gg**i for i in range(max(t.degrees()[1] for t in fs)+1)]
        def readr(P):
            a=[K(0)]*(P.degrees()[0]+1)
            for (i,j,k,l),v in P.to_dict().items():
                assert k==l==0
                a[i]+=int(v)*gp[j]
            return W(a)
        pr=list(map(readr,(a,b,x)))
        cm=reduce(lambda a,b:a.gcd(b),pr)
        print("diag",m.degree(),typ,"r degrees",[v.degree() for v in pr],"gcd",cm.degree(),flush=True)
        assert [u.degree() for u in pr]==[30,37,43] and cm.degree()==1
        rr=-cm[0]/cm[1]
        if typ==0:
            assert pr[0].gcd(readr(Lr))==cm
            assert reduce(lambda a,b:a.gcd(b),[pr[0]//cm,*pr[1:]])==1
            seen[("Gauss",m.degree())]+=1
            continue
        rp=[rr**i for i in range(max(t.degrees()[0] for t in fs)+1)]
        def reads(P):
            a=[K(0)]*(P.degrees()[2]+1)
            for (i,j,k,l),v in P.to_dict().items():
                assert l==0
                a[k]+=int(v)*gp[j]*rp[i]
            return W(a)
        ss=list(map(reads,(q,A,B,d)))
        cs=reduce(lambda a,b:a.gcd(b),ss)
        print("diag",m.degree(),"s degrees",[v.degree() for v in ss],"gcd",cs.degree(),flush=True)
        assert [ss[j].degree() for j in (0,1,3)]==[2,9,8] and cs.degree()==1
        s_degrees[(m.degree(),ss[2].degree())]+=1
        s=-cs[0]/cs[1]
        sp=[s**i for i in range(max(t.degrees()[2] for t in fs)+1)]
        def ready(P):
            a=[K(0)]*(P.degrees()[3]+1)
            for (i,j,k,l),v in P.to_dict().items():
                a[l]+=int(v)*gp[j]*rp[i]*sp[k]
            return W(a)
        yy=list(map(ready,(F,Q5,P5,A5,T5,G)))
        print("diag",m.degree(),"y degrees",[v.degree() for v in yy],flush=True)
        assert yy[0].degree()==1
        y=-yy[0][0]/yy[0][1]
        v=[u(y)==0 for u in yy]
        assert all(v)
        assert late(K,W,gg,rr,s,y,[ready(z)[0] for z in H])==1
        seen[("arithmetic rear",m.degree())]+=1
    assert seen==Counter({("Gauss",6):2,("arithmetic rear",1):3,("arithmetic rear",2):2,
                          ("arithmetic rear",3):1,("arithmetic rear",243):1,("arithmetic rear",282):1})
    assert s_degrees==Counter({(1,7):2,(1,6):1,(2,7):2,(3,7):1,(243,7):1,(282,7):1})
    print("actual Q4 stays degree2 throughout; auxiliary B degree drops only in one degree-1 field",flush=True)
    print("ordinary arithmetic eighth excluded for every actual silence placement",flush=True)
    print("arithmetic local census",dict(seen),flush=True)

if __name__=="__main__":
    H=cached(argv[1]) if len(argv)>1 else exact_head()[1]
    N,U=check_locator(H)
    local(H,N,U)
