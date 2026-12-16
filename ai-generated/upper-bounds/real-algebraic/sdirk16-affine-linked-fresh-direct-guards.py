#!/usr/bin/env python3
"""Shared direct projections for the regular fresh-terminal affine ingress."""
assert __debug__
from pathlib import Path
from runpy import run_path
r=run_path(str(Path(__file__).resolve().with_name("sdirk16-affine-linked-fresh-finite-clocks.py")))
globals().update((n,r[n])for n in ("u","one","zero","Ball","margin","sep","M","mu","peval","hull",
                                  "mul","add","sub","scale","itp","syl","prefix_syl","root",
                                  "terminal_minors","model_provider","link","cover","tighten"))
ROLES=((0,1),(0,2),(1,0),(1,2),(2,0),(2,1))
CAPS=((90,97,40),(90,97,40),(98,99,38),(98,107,38),(104,102,52),(104,110,52))

def qdata(a,t):
    d=model_provider["old_polys"](a,u);old=[one,a,d[0]];tau=old[t]
    Q,Kn,Cn=(d[j]for j in (11,13,15))
    q0,q1,q2,q3=[M([zero]*j+Q)for j in range(4)]
    return old,(q0,q1,q2,q3),(tau*q1-q2,tau*q0-q1)
def e_data(a,T,t):
    d=model_provider["old_polys"](a,u);old=[one,a,d[0]];tau=old[t]
    Do,S,e,H,h=(d[j]for j in (1,2,3,4,6))
    Kn,Cn,cs=(d[j]for j in (13,15,14))
    Q=d[11];Qt=hull(old[:t]+old[t+1:])
    beta=sep((Do,Do*S,S)[t])
    m,v,w=(peval(F,T)for F in terminal_minors(a,t))
    J=w+tau*v-tau*tau*m
    U=[(Kn[1]+tau*Kn[2])*w-Kn[0]*(v-tau*m),
       Kn[2]*(w+tau*v)+(Kn[0]+tau*Kn[1])*m]
    E=scale(sub(mul(Cn,U),scale(Qt,2*H*J)),one/beta)
    return d,old,J,U,E
def direct(a,T,t,i):
    d,old,J,U,E=e_data(a,T,t)
    b,Do,S,e,H,Gb,h=d[:7];tau,x=old[t],old[i]
    Q,Kn,cs,Cn=(d[j]for j in (11,13,14,15))
    q0,q1,q2,q3=[M([zero]*j+Q)for j in range(4)]
    B=[q2-T*q1,T*q0-q1];c=q3-T*q2
    Z=[c,-B[0]]
    beta=sep((Do,Do*S,S)[t])
    m,vm,w=(peval(P,T)for P in terminal_minors(a,t))
    f=mu(Kn)
    def marked(P):
        return -B[1]*P[0]+B[0]*P[1]+c*(P[2]if len(P)==3 else zero)
    fd=[f[1]+tau*f[2]+tau*tau*f[3],f[2]+tau*f[3],f[3]]
    Bflat=-J*marked(fd)+peval(f,tau)*marked([vm-tau*m,-m])
    Uh=add(scale(B,U[0]),scale(Z,U[1]))
    # Cross-check the exact polynomial normalization at every sampled point.
    assert (Bflat*cs/beta-(c*E[2]+B[0]*E[1]-B[1]*E[0])).contains0()
    p0=4*a**3-18*a*a+26*a-12
    P=[p0,-2*h*(a+1),h]
    L=add(scale(B,P[1]),scale(add([zero]+B,Z),h))
    Hx=add(mul(B,[p0,4*e]),scale(Z,-3*(e+h)),mul(sub(Z,mul([2*one,one],B)),P))
    X=sub(mul(L,Uh),scale(Hx,Bflat))
    R=u["RT"](T);Ri=peval(R,x)
    Br,_,_=model_provider["old_model"](a,u,R,d)
    Br=scale(Br,one/sep((a-1)**2*S*Do))
    A1=sub(mul(Br,[peval(mu([zero]+Kn),x),-peval(f,x)]),scale(P,H*Ri))
    A2=sub(scale(Br,peval(mu(f),x)),scale(sub([4*e],P),H*Ri))
    I=add(scale(A1,Bflat),mul(A2,Uh))
    assert list(map(len,(E,X,I)))==[3,5,4]
    return E,X,I
def project(a,t,i,which,site=None):
    old,qs,(t0,t1)=qdata(a,t if site is None else site)
    T=t0/sep(t1)
    E,X,I=direct(a,T,t,i)
    H0=sep((a-3)*(a-2)**2*(a-1)**3)
    e=4*a**3-24*a*a+39*a-17
    return syl(E,(X,I)[which])*t1**16/(H0*(sep(e)**2 if t==2 else one))
def direct_structural_guards():
    # Reuse the exact old C, e and endpoint normalizations and the degree-six old model bank.
    r["za_symbolic_units"]()
    r["x_reflect_seed"]()
    r["old_u_structural_units"]()
    from sympy import Poly, QQ, expand, rem, symbols
    a,X=symbols("a X");b=2*a-1
    D=a**3-7*a*a+10*a-2;S=a*a-4*a+2;e=4*a**3-24*a*a+39*a-17
    H=(a-3)*(a-2)**2*(a-1)**3;h=3*a-5;Fs=(a-1)**2*S*e
    x1,xa,xb=X-1,X-a,X-b;Q=x1*xa*xb
    G=QQ.poly_ring(a);p=lambda f:Poly(f,X,domain=G)
    K=p(D*(-2+4*X-X*X)-2*h*x1*xa)
    h0=K.nth(2)-3*D
    C1=S*K.nth(2)-h0;C0=3*S*D+3*S*K.nth(1)/2+S*h0+h0
    assert expand(C1-(-a**5+11*a**4-42*a**3+62*a*a-34*a+6))==0
    assert Poly(e,a).gcd(Poly(b,a)).degree()==0
    assert rem(K.as_expr()-K.nth(2)*(X-b)*(X-b/3),e,a)==0
    den=Poly((a-1)**2*S*D,a)
    for j in range(5):
        FR=p(S*e*xa*xb+2*e*a**j*x1*xb-D*b**j*x1*xa)
        UR=(K*FR-p(2*D*Fs*X**j)).exquo(p(Q))
        BR=p(C0+C1*X)*UR-p(2*H)*FR
        B=[Poly(BR.nth(n),a).exquo(den).as_expr()for n in range(3)]
        assert rem(C1*C1*B[0]-C0*C1*B[1]+C0*C0*B[2],H,a)==0

def eval_center(F,a):
    m=(a.lo+a.hi)//2
    return peval(link["taylor"](F,Ball(m)),Ball(a.lo-m,a.hi-m))

def affine_btau_guards():
    for t,d in enumerate((2,3,3)):
        N,D=(itp(d,lambda a:qdata(a,t)[2][j])for j in (0,1))
        assert margin(syl(N,D))>Ball.unit//(1<<17)

def btau_role(t,i,p,q,n):
    X,I=[itp(deg,lambda a:project(a,t,i,j))for deg,j in ((p,0),(q,1))]
    sep(X[-1]);sep(I[-1])
    P,Q=(X,I) if p<=q else (I,X)
    old=root(P);assert len(old)==n
    cut=min(margin(eval_center(Q,a))for a in old)
    assert cut>Ball.unit//(1<<127)
    print("Old penultimate B=0: tau/third",t,i,"early/third degrees",p,q,
          "old cover/margin floor",(n,cut.bit_length()-1-Ball.bits),flush=True)

def constant_C():
    old=root([v*one for v in (6,-34,62,-42,11,-1)])
    assert len(old)==3
    counts=[];cuts=[]
    for a in old:
        row=[]
        for t,i in ROLES:
            def norm(T,j):
                E,X,I=direct(a,T,t,i)
                return prefix_syl(E,(X,I)[j])
            X,I=[itp(16,lambda T:norm(T,j))for j in range(2)]
            sep(X[-1])
            T0=root(X);row.append(len(T0))
            cuts.extend(margin(eval_center(I,T))for T in T0)
        counts.append(tuple(row))
    assert counts==[(4,4,4,4,6,6),(6,6,4,4,4,4),(4,4,4,4,4,4)]
    assert len(cuts)==80 and min(cuts)>Ball.unit//(1<<48)
    print("Constant C: complete terminal counts",counts,
          "total/margin floor",(len(cuts),min(cuts).bit_length()-1-Ball.bits),flush=True)


# Linear endpoint: the original padded projective degrees and model rows.
def linear_bcover(P):
    return [tighten(P,B)or B for B in cover(P,100)]
def linear_now_polys(a,t,i,project=True):
    data=model_provider["old_polys"](a,u)
    b,Do,S,e,H,Gb,h=data[:7]
    Q,Kn,cs,Cn=(data[j]for j in (11,13,14,15))
    old=[one,a,b];tau,x,d=old[t],old[i],old[3-i-t]
    Qt=hull([x,d]);m,v,w=terminal_minors(a,t)
    J=add(w,scale(v,tau),scale(m,-tau*tau))
    w1=add(scale(add(w,scale(v,tau)),Kn[2]),scale(m,Kn[0]+tau*Kn[1]))
    w0=sub(scale(w,Kn[1]+tau*Kn[2]),scale(sub(v,scale(m,tau)),Kn[0]))
    # Exactly Cn'[X]U_n - 2H*J, primitive old coefficient normalization.
    D2=scale(add(scale(w1,Cn[1]),scale(J,-2*H)),one/sep((Do,Do*S,S)[t]))
    q0,q1,q2,q3=[M([zero]*j+Q)for j in range(4)]
    l=[-q1,q0];B0=[q2,-q1];c=[q3,-q2]
    Bt=add(B0,scale(l,tau))
    psi=add(scale(c,Kn[2]),scale(B0,Kn[1]),scale(l,-Kn[0]))
    V=scale(Bt,2*H)
    W=add(scale(psi,Cn[1]),scale(sub(c,scale(B0,tau)),-2*H))
    if not project:
        V,W=w1,w0
    Theta=add(scale(V,Cn[0]-Cn[1]*Qt[1]),scale(W,Cn[1]))
    Y=add(scale(V,Cn[1]*Qt[0]),scale(W,-Cn[0]))
    By=add(mul(B0,Theta),mul(l,Y));Z=sub(mul(c,Theta),mul(B0,Y))
    Uh=add(mul(W,By),mul(V,Z))
    f=mu(Kn)
    p0=4*a**3-18*a*a+26*a-12;p1=-2*h*(a+1)
    Ph=add(scale(mul(Theta,Theta),p0),scale(mul(Theta,Y),p1),scale(mul(Y,Y),h))
    g1=peval(mu([zero]+Kn),x);f_i=peval(f,x);g2=peval(mu(f),x)
    def eqs(T,third,norm=True):
        th,y,b,z,uh,ph=(peval(F,T)for F in (Theta,Y,By,Z,Uh,Ph))
        if not third:
            L=p1*th*b+h*(y*b+th*z)
            second=4*e*y*b+th*p0*b-3*(e+h)*th*z
            return cs*th*L*uh-b*(th*th*second+(th*z-(y+2*th)*b)*ph)
        R=u["RT"](T);ri=peval(R,x)
        B,_,_=model_provider["old_model"](a,u,R,data)
        F=(a-1)**2*S*Do
        if norm:
            B=scale(B,one/sep(F));F=one
        Bh=B[0]*th*th+B[1]*th*y+B[2]*y*y
        lhs=Bh*(th*g1-y*f_i)-th*H*F*ph*ri
        rhs=Bh*g2-H*F*(4*e*th*th-ph)*ri
        return b*lhs+cs*uh*rhs
    # Return projective pair BEFORE switching to original pair, for restore.
    return D2,eqs,(Bt,add(scale(psi,Cn[1]),scale(sub(c,scale(B0,tau)),-2*H)),
                   Theta,Y,By,Z,Uh)
def linear_restore_pair(a,t):
    b,D,S,e,H,Gb,h,*_=data=model_provider["old_polys"](a,u)
    Kn,Cn=data[13],data[15];Q=data[11];tau=(one,a,b)[t]
    q0,q1,q2,q3=[M([zero]*j+Q)for j in range(4)]
    l=[-q1,q0];B0=[q2,-q1];c=[q3,-q2]
    Bt=add(B0,scale(l,tau))
    r=add(scale(sub(c,scale(B0,tau)),(S,one,D)[t]*Kn[2]),scale(l,(one,-one,-e)[t]*Cn[1]))
    return Bt,r
def linear_graph_center(a,t,mode):
    d=model_provider["old_polys"](a,u)
    old=(one,a,d[0]);tau=old[t];Q=d[11]
    q0,q1,q2,q3=[M([zero]*j+Q)for j in range(4)]
    b=[q2,-q1];l=[-q1,q0];c=[q3,-q2]
    B=add(b,scale(l,tau));L=sub(c,scale(b,tau))
    if mode==0:return B[-1]
    return B[0]*L[1]-B[1]*L[0]
def linear_gnorm(a,t):
    B,V=linear_restore_pair(a,t)
    return B[0]*V[1]-B[1]*V[0]
linear_CAPS=((136,125,35),(136,125,35),(111,95,10),(111,103,15),(141,122,31),(141,130,32))

def linear_structural():
    from sympy import Poly, QQ, cancel, expand, rem, symbols
    a,X=symbols("a X")
    b=2*a-1;D=a**3-7*a*a+10*a-2;S=a*a-4*a+2
    e=4*a**3-24*a*a+39*a-17;h=3*a-5;H=(a-3)*(a-2)**2*(a-1)**3
    cs=3*S*D
    x1,xa,xb=X-1,X-a,X-b
    Q=x1*xa*xb
    G=QQ.poly_ring(a)
    p=lambda x:Poly(x,X,domain=G)
    K=p(D*(-2+4*X-X*X)-2*h*x1*xa)
    h0=K.nth(2)-3*D
    C1=S*K.nth(2)-h0;C0=cs+3*S*K.nth(1)/2+S*h0+h0
    Cn=C0+C1*X
    assert expand((C1+S*D)*K.nth(2)-2*H)==0
    for t,tau in enumerate((1,a,b)):
        Qt=p(Q).exquo(p(X-tau))
        beta=(D,D*S,S)[t]
        n=p(Cn*(K.nth(1)+(X+tau)*K.nth(2)))-p(2*H)*Qt
        for _,c in n.terms():
            Poly(c,a).exquo(Poly(beta,a))
        assert expand(K.as_expr().subs(X,tau)-beta*(1,-1,-e)[t])==0
        lc=(S,1,D)[t]*K.nth(2)*tau*tau+C1*(1,-1,-e)[t]
        assert Poly(lc,a).degree()==(5,4,7)[t]
    for pole,tau in ((S,1),(D,b)):
        Qt=p(Q).exquo(p(X-tau))
        assert rem(K.as_expr()-K.nth(2)*Qt.as_expr(),pole,a)==0
        assert rem(Cn-C1*(X-tau),pole,a)==0
        assert rem(C1*K.nth(2)-2*H,pole,a)==0
    assert all(Poly(f,a).gcd(Poly(g,a)).degree()==0 for f,g in ((D,S),(D,H),(S,H)))
    for j in (1,2,3):
        assert all(f.subs(a,j)!=0 for f in (D,S,C1,e))
    omega=-C0/C1
    p0=4*a**3-18*a*a+26*a-12
    P=h*(X*X-2*(a+1)*X)+p0
    # The shared direct guard already checks the free-quartic model and the
    # other ghost identity at omega, including its unit denominator.
    n,d=cancel(((C1-cs)*P+4*e*cs).subs(X,omega)).as_numer_denom()
    assert rem(n,H,a)==0 and Poly(d,a).gcd(Poly(H,a)).degree()==0
def linear_graph_guards(t):
    G=itp((9,8,11)[t],lambda a:linear_gnorm(a,t));sep(G[-1])
    D=[-2*one,10*one,-7*one,one];S=[2*one,-4*one,one]
    L=itp(2 if t==0 else 3,lambda a:linear_graph_center(a,t,0))
    V=itp(4 if t==0 else 6,lambda a:linear_graph_center(a,t,1))
    unit=min(margin(syl(G,Q))for Q in (D,S,L,V,hull([one,2*one,3*one])))
    assert unit>Ball.unit//(1<<47)
    B=linear_bcover(G)
    assert len(B)==(5,4,7)[t]
    return B

def linear_restored(t,i,old):
    cuts=[]
    for a in old:
        B,V=linear_restore_pair(a,t)
        F=max((B,V),key=lambda P:margin(P[-1]))
        T=-F[0]/sep(F[1])
        _,R,_=linear_now_polys(a,t,i,False)
        cuts.append(max(margin(R(T,True,False)),margin(R(T,False))))
    assert min(cuts)>Ball.unit//(1<<49)
    return len(cuts),min(cuts).bit_length()-1-Ball.bits

def linear_ordinary(t,i,ecap,icap,n):
    def norm(a,third):
        E,R,_=linear_now_polys(a,t,i)
        D=a**3-7*a*a+10*a-2;S=a*a-4*a+2
        beta=sep((D,D*S,S)[t])
        H0=sep((a-3)*(a-2)**2*(a-1)**3)
        G=sep(linear_gnorm(a,t));cross=sep((S,one,D)[t])
        factor=G**(4 if third else 5)*H0**(4 if third else 2)*beta**(8 if third else 10)*cross**2
        return syl(E,itp(7,lambda T:R(T,third)))/factor
    P,Q=[itp(cap,lambda a:norm(a,j))for cap,j in ((icap,True),(ecap,False))]
    sep(P[-1]);sep(Q[-1])
    old=linear_bcover(P)
    assert len(old)==n
    m=min(margin(eval_center(Q,a))for a in old)
    assert m>Ball.unit//(1<<94)
    return n,m.bit_length()-1-Ball.bits

def linear_main(args):
    assert args in ([],["--guards"],*([str(j)]for j in range(6)))
    linear_structural()
    chosen=range(6) if args in ([],["--guards"]) else (int(args[0]),)
    cache={}
    for j in chosen:
        t,i=ROLES[j]
        if t not in cache:cache[t]=linear_graph_guards(t)
        rc=linear_restored(t,i,cache[t])
        if args!=["--guards"]:
            E,I,n=linear_CAPS[j]
            print("linear endpoint tau/third",t,i,"early/third degrees",E,I,
                  "complete old / margin floor",linear_ordinary(t,i,E,I,n),
                  "restored / margin floor",rc,flush=True)
        else:
            print("linear endpoint tau/third",t,i,"restored / margin floor",rc,flush=True)


OTHER_OLD_B_COVERS={(0,1):34,(0,2):42,(1,0):30,(1,2):42,(2,0):42,(2,1):48}

def other_old_b(args):
    assert args in ([],["0"],["1"],["2"])
    direct_structural_guards()
    affine_btau_guards()
    for (site,t),n in OTHER_OLD_B_COVERS.items():
        if args and site!=int(args[0]):
            continue
        m=(9,7,10)[t]
        d=(2,3,3)[site]
        removed=6+6*(t==2)
        cap=4*m+28+16*d-removed
        orders=[i for i in range(3)if i!=t]
        E=itp(cap,lambda a:project(a,t,orders[0],0,site))
        sep(E[-1])
        old=root(E)
        assert len(old)==n
        cuts=[]
        for i in orders:
            ideg=3*m+2*(18+4*(i!=0))+16*d-removed
            I=itp(ideg,lambda a:project(a,t,i,1,site))
            cuts.append(min(margin(eval_center(I,a))for a in old))
        assert min(cuts)>Ball.unit//(1<<85)
        print("Other old B zero: site/tau",site,t,"early degree",cap,
              "old cover",n,"literal-third margin floors",
              tuple(x.bit_length()-1-Ball.bits for x in cuts),flush=True)

def direct_main(args):
    assert args in ([],["--guards"],["--constant-C"],["--B-tau-zero"],
                        *([str(j)]for j in range(6)))
    direct_structural_guards()
    if args in ([],["--constant-C"]):
        constant_C()
    if args != ["--constant-C"]:
        affine_btau_guards()
        if args==["--guards"]:
            print("Direct guards: universal old factors and three affine terminal-pair units.",flush=True)
        else:
            roles=range(6) if args in ([],["--B-tau-zero"]) else (int(args[0]),)
            for j in roles:
                btau_role(*ROLES[j],*CAPS[j])

if __name__=="__main__":
    from sys import argv
    if argv[1:2]==["--linear-endpoint"]:
        direct_structural_guards()
        linear_main(argv[2:])
    elif argv[1:2]==["--other-old-B"]:
        other_old_b(argv[2:])
    else:
        direct_main(argv[1:])
