from sympy import Matrix, Poly, QQ, S, cancel, fraction, integrate, resultant, symbols

A,u,x,V = symbols("A u x V")
J = lambda f: integrate(f,x)
def JA(f):
    return cancel(sum(c*A**(i+1)/(i+1) for (i,),c in Poly(f,x).terms()))
def LP(f):
    return cancel(sum(c*A**i/((i+1)*(i+2)) for (i,),c in Poly(f,x).terms()))
def num(f,t=A):
    return Poly(fraction(cancel(f))[0],t,domain=QQ)
def primitive(f):
    return num(f).primitive()[1].clear_denoms()[1]
def strip(F,G):
    while (g:=F.gcd(G)).degree()>0:
        F=F.exquo(g)
    return F.monic()

early=(("STAR",A,4-A,4-A),("AP2",A,2*A-1,2*A-1),("AP3",(A+1)/2,A,(A+1)/2))
late=(("STAR",1+u,3-u),("AP",1+u,1+2*u))
def head(name,y,z):
    a=y-1
    k,H=1+2*a-a*a,-2+a+4*a*a-a**3
    S0=2*x-1-x*x/2
    U=Poly(cancel(S0 if name=="STAR" else S0+(3*a-2)*(x-1)*(x-y)/H),x)
    h=1+(x-1)/k
    D=2*(x+h)/3
    B=cancel(h-1-U.nth(1)-U.nth(2)*D)
    T=(x-1)*(x-y)*(x-z)
    m=cancel(J(U.as_expr())-U.as_expr())
    return k,H,U,D,B,T,m
def known_v(s):
    d=(x-A)*(x-1)*(x-s)
    return cancel(JA(x*d)/JA(d)),JA(d)
def mod_tools(C,t):
    def red(f):
        a,b=map(lambda h:Poly(h,t,domain=QQ),fraction(cancel(f)))
        assert C.gcd(b).degree()==0
        return (a*b.invert(C)).rem(C).as_expr()
    def px(f):
        return sum(red(c)*x**i for (i,),c in Poly(f,x).terms())
    def hit(f,s):
        return red(f.subs(x,s))
    def fit(ts,vs):
        F=0
        for i,s in enumerate(ts):
            j,k=[j for j in range(3) if j!=i]
            y,z=ts[j],ts[k]
            F+=red(vs[i]/((s-y)*(s-z)))*(x-y)*(x-z)
        return px(F)
    return red,px,hit,fit
def crossed(C,par,name,y,z,a,v,t,ord_labels,first_in_head):
    red,px,ev,fit=mod_tools(C,par)
    unit=lambda f:C.gcd(Poly(red(f),par,domain=QQ)).degree()==0
    a,v,t=map(red,(a,v,t))
    assert red(a-t-2)==0
    k,H,U,D,B,T,m=head(name,y,z)
    U,D,B,T,m=map(px,(U.as_expr(),D,B,T,m))
    old=(S.One,y,z)
    gs=[ev(U,r) for r in old]
    gap=y-1
    tap=red(2*gap*(3*gap-2)/H) if name!="STAR" else 0
    L=Matrix([[1,0,0],[gap,1,0],[z-1-tap,tap,1]])
    eold=L*Matrix([r**3 for r in old])-Matrix([r**4/4 for r in old])
    assert all(unit(g) for g in gs)
    Pe=fit(old,[red(e/g) for e,g in zip(eold,gs)])
    mu=lambda f:px(J(f)-f)
    bv,tv=(ev(f,v) for f in (B,T))
    assert unit(bv) and unit(tv)
    c=red(ev(m,v)/bv)
    delta=red(c-ev(U,v))
    assert unit(c) and unit(delta)
    S0=Poly(x**3-T,x)
    Ce=px(S0.nth(1)+D*S0.nth(2)-Pe)
    e4=ev(-mu(T)+c*Ce,v)
    assert unit(e4)
    UA=ev(U,a)
    anchor=UA if first_in_head else c
    b=red(UA-anchor+c*delta*(ev(Ce,a)+ev(B,a)*tv/delta)/e4)
    assert unit(b-anchor)
    if first_in_head:
        o,z0=ord_labels
        gfit=fit((o,z0,v),(ev(U,o),ev(U,z0),c))
        To=(x-o)*(x-z0)*(x-v)
    else:
        gfit=U
        To=T
    VA=ev(gfit,a)
    d0=red(anchor+b-VA)
    sigma=red((anchor-VA)*(b-VA)/ev(To,a))
    pf=px(-(x-a)*gfit)
    pz=px(d0*gfit+sigma*To)
    mup=mu(pf)
    muA=ev(mup,a)
    if not muA:
        return "mu"
    Lam=fit(old,[red(-ev(mup,r)/g) for r,g in zip(old,gs)])
    d=red(-(ev(mup,v)+c*ev(Lam,v))/(c*delta))
    cut=red(d*(t-a)*ev(mu(pz),a)+(ev(Lam,t)+d*(ev(gfit-U,t)+d0))*muA)
    assert unit(cut)
    return "cross"

def ordinary_sixth():
    scores,regular,special,last=[],[],[],[]
    for name,y,z,s in early:
        k,H,U,D,B,T,m=head(name,y,z)
        v0,j0=known_v(s)
        C=primitive(JA((x-A)*(x-1)*(x-s)*(x-A+2))/A**2)
        Q=[primitive(B.subs(x,b)) for b in (A,S.One,s)]
        p=[Poly(r,A,modulus=13) for r in (C,*Q)]
        assert tuple(f.degree() for f in (C,*Q))==tuple(f.degree() for f in p)
        scores.append(tuple(int(resultant(p[0],r))%13 for r in p[1:]))
        for i,t in enumerate((S.One,s,A-2)):
            W=num(t-A+2).monic() if i<2 else C.monic()
            if name=="STAR" and i<2:
                assert num(s-1).rem(W).is_zero
                special.append((name,i,"duplicate"))
                continue
            assert W.gcd(num(B.subs(x,A))).degree()==0
            if i<2:
                assert W.gcd(num(j0)).degree()==0
            v=t if i==2 else v0
            lost=W.gcd(num((y-2)*(y-3))) if name!="STAR" else num(1)
            if lost.degree():
                assert W.exquo(lost).degree()==0
                red,px,hit,fit=mod_tools(W,A)
                a=red(y-1)
                assert a in (1,2)
                c=2 if a==1 else 1
                assert px(U.as_expr())==(x/2 if a==1 else S.Half)
                assert px(B)==((x-2)/2 if a==1 else x-1)
                assert red(v-c) and red(A-c)
                special.append((name,i,"departure"))
                continue
            assert crossed(W,A,name,y,z,A,v,t,(S.One,s),True)=="cross"
            regular.append((name,i,W.degree()))
    assert scores==[(5,12,4),(8,7,7),(2,9,2)]
    assert regular==[("STAR",2,3),("AP2",1,1),("AP2",2,3),("AP3",2,3)]
    assert len(special)==5
    for name,y,z in late:
        k,H,U,D,B,T,m=head(name,y,z)
        for i,t in enumerate((S.One,y,z)):
            a=t+2
            C=num(LP(T).subs(A,a),u).monic()
            if not C.degree():
                assert (name,i)==("STAR",0)
                last.append((name,i,0,"empty"))
                continue
            assert C.gcd(num(u*k*(y-z)*(z-1)*(H if name!="STAR" else 1)*a*T.subs(x,a),u)).degree()==0
            out=crossed(C,u,name,y,z,a,a,t,(),False)
            last.append((name,i,C.degree(),out))
    assert last==[("STAR",0,0,"empty"),("STAR",1,3,"cross"),("STAR",2,3,"cross"),
                  ("AP",0,1,"cross"),("AP",1,3,"cross"),("AP",2,3,"mu")]
    print("Ordinary sixth: singleton p13",scores)
    print("Ordinary repeated sixth: early regular",regular,"special",special)
    print("Ordinary repeated sixth: all-ordinary head",last)

def triple_sixth_early():
    rows=[]
    for name,y,z,s in early:
        a=y-1
        k,H,U,D,B,T,m=head(name,y,z)
        v,j0=known_v(s)
        guard=num(A*(A-1)*(s-1)*(s-A)*k*(H if name!="STAR" else 1)
                  *(v-A)*(v-1)*(v-s)*(y-1)*j0)
        g0=U.eval(A)
        for i,b in enumerate((S.One,s,v)):
            if i==2:
                Q=(x-b)*U.as_expr()
                assert strip(num(JA(Q)-(A-b)*g0/2).gcd(num(JA((x-A)*Q))),guard).degree()==0
                rows.append((name,i,0))
                continue
            d=(s,S.One)[i]
            p0=(d-V)*g0*(x-d)*(x-V)+(V-A)*U.eval(d)*(x-A)*(x-V)
            p1=(A-d)*(x-A)*(x-d)
            def obs(f):
                q=(x-b)*f
                return [cancel((JA(q)-q.subs(x,A)/2).subs(V,v)),
                        cancel(JA((x-A)*q).subs(V,v))]
            p,q=obs(p0),obs(p1)
            det=num(p[0]*q[1]-p[1]*q[0])
            W=strip(det,guard)
            assert strip(det.gcd(num(B.subs(x,b))),guard).degree()==0
            d0,d1=cancel(-m.subs(x,v)),cancel(B.subs(x,v))
            R=det.gcd(num(p[0]*d1-q[0]*d0)).gcd(num(p[1]*d1-q[1]*d0))
            assert strip(R,guard).degree()==0
            rows.append((name,i,W.degree()))
    print("Triple sixth: early triple retained determinant degrees",rows)

def triple_sixth_late():
    rows=[]
    for name,y,z in late:
        k,H,U,D,B,T,m=head(name,y,z)
        eta=cancel(U.nth(2)*(S.One/3-B.diff(x)))
        C=fraction(LP(T))[0]
        oldguard=num(u*k*(y-z)*(z-1)*(H if name!="STAR" else 1),u)
        for i,b in enumerate((S.One,y,z)):
            Q=fraction(LP((x-b)*U.as_expr()-U.nth(2)*T))[0]
            E=fraction(cancel(B.subs(x,A)*(JA((x-b)*U.as_expr())-(A-b)*U.eval(A)/2)
                      +eta*(A-b)*(JA(T)-T.subs(x,A)/2)))[0]
            assert (Poly(C,A).degree(),Poly(Q,A).degree(),Poly(E,A).degree())==(3,1 if (name,i)==("STAR",0) else 2,5)
            R=Poly(resultant(C,Q,A),u,domain=QQ)
            assert strip(R.gcd(num(B.subs(x,b),u)),oldguard).degree()==0
            F=Poly(resultant(C,E,A),u,domain=QQ)
            W=strip(R.gcd(F),oldguard)
            ex={("STAR",1):-1,("STAR",2):3,("AP",1):-1,("AP",2):-S.Half}
            if (name,i) in ex:
                v=ex[(name,i)]
                assert W.as_expr()==u-v and b.subs(u,v)==0
                a,q,e=(Poly(f.subs(u,v),A,domain=QQ) for f in (C,Q,E))
                assert a.gcd(q).gcd(e).monic().as_expr()==A
                rows.append((name,i,str(v)))
            else:
                assert W.degree()==0
                rows.append((name,i,"none"))
    print("Triple sixth: all-ordinary head restored old u (A gcd A)",rows)

if __name__=="__main__":
    ordinary_sixth()
    triple_sixth_early()
    triple_sixth_late()
