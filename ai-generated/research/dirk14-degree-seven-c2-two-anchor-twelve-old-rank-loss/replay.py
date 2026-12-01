#!/usr/bin/env python3
"""Exact co-site 8, live separated 9, and three pure rows over QQ(sqrt(14))."""
from functools import lru_cache
from itertools import combinations_with_replacement
from math import prod
from sympy import Matrix, Poly, QQ, Rational, cancel, factor, sqrt, symbols

K=QQ.algebraic_field(sqrt(14),sqrt(11))
co=K.convert
out=K.to_sympy
O,Z=K.one,K.zero
t=symbols("t")
pto=lambda p:Poly(p,t,domain=K)
T=pto(t)
P0=pto(0)
P1=pto(1)
def poly(vs):
    return Poly.from_list(list(map(out,vs)),t,domain=K)
lin=lambda u:poly([O,-u])
def Pval(p,y):
    return p.rep.eval(y)
def J(p,y):
    return Pval(p.integrate(),y)
def dot(p,q):
    return sum((a*b for a,b in zip(p,q)),Z)
def card(nodes):
    assert len(set(nodes))==len(nodes)
    return [prod((lin(y) for y in nodes if x!=y),start=P1).mul_ground(
        O/prod((x-y for y in nodes if x!=y),start=O)) for x in nodes]
def interp(nodes,ys):
    return sum((c.mul_ground(y)for c,y in zip(card(nodes),ys)),start=P0)
def solve(A,b):
    n=len(b)
    U=[list(row)+[z]for row,z in zip(A,b)]
    for j in range(n):
        k=next(i for i in range(j,n)if U[i][j])
        U[j],U[k]=U[k],U[j]
        z=O/U[j][j]
        U[j]=[z*x for x in U[j]]
        for i in range(n):
            if i==j:continue
            z=U[i][j]
            if z:U[i]=[a-z*d for a,d in zip(U[i],U[j])]
    return [u[-1]for u in U]
def rank(M):
    A=[list(row)for row in M]; i=0
    for j in range(len(A[0]) if A else 0):
        p=next((k for k in range(i,len(A))if A[k][j]),None)
        if p is None:continue
        A[i],A[p]=A[p],A[i]
        w=A[i]
        for k in range(i+1,len(A)):
            q=A[k][j]/w[j]
            if q:A[k]=[b-q*a for a,b in zip(w,A[k])]
        i+=1
    return i


def fixture():
    a,b=co(-1),co(2)
    r,z,v=map(co,[Rational(4,7),(6-sqrt(14))/11,(6+sqrt(14))/11])
    sites=[Z,r,z,v,O]
    P=pto(t*(t**3-12*t**2/7+6*t/7-Rational(4,35)))
    E=P.integrate()
    Tb=(T*P).integrate()
    C2,C3,C4,C5=[prod(map(lin,sites[:d]),start=P1)for d in (2,3,4,5)]
    Q5=C5.integrate()
    D=pto(-2*(t-1))
    U=pto(-(t-1)*(31*t-4)/12)
    M=pto(5*(t-1)*(55*t-52)/132)
    assert C5==(E-D*P).mul_ground(co(Rational(5,11)))
    assert (Tb-P*U).rem(C5)==P0 and (Q5+P*M).rem(C5)==P0
    assert J(C5,O)==J(T*C5,O)==J(P,O)==J(T*P,O)==Z
    qs=[Pval(P,y)for y in sites]
    assert all(qs[1:])
    K3=interp([r,z],[-J(C3,y)/qy for y,qy in zip(sites[1:3],qs[1:3])])
    K4=interp([r,z,v],[-J(C4,y)/qy for y,qy in zip(sites[1:4],qs[1:4])])
    assert K3.degree()==K4.degree()==1
    Lr=J(C2,r)/(qs[1]*Pval(C2,a))
    Lprime=-co(K3.nth(1))
    beta=(Lprime-Pval(C3,a))/Pval(C3,b)
    assert Lr and beta
    ha=a**3/co(6)
    hb=-ha/beta
    amp=ha*Lr
    assert ha and hb and amp
    L=lambda p,y:(Lr+y-r)*Pval(p,a)+beta*(y-r)*Pval(p,b)
    def G(p):
        A=p
        Y=P0
        for basis,val in ((C5,M),(C4,K4),(C3,K3)):
            xc=co(A.nth(basis.degree()))
            A=A-basis.mul_ground(xc)
            Y=Y+val.mul_ground(xc)
        assert A.degree()<=2
        return Y-poly([L(A,O)-L(A,Z),L(A,Z)])
    assert G(C5)==M
    assert (G(C3)+poly([L(C3,O)-L(C3,Z),L(C3,Z)])).degree()==0
    R0=D+G(P)
    R1=U+G(T*P)
    assert R0.degree()<=1 and R1.degree()<=2
    # Exact real spacing of the chosen embedding, apart from clock 1.
    lo,hi=Rational(37,10),Rational(19,5)
    assert 0<lo and lo**2<14<hi**2
    assert 0<Rational(1,8)<(6-hi)/11<(6-lo)/11<Rational(1,3)<Rational(4,7)
    assert Rational(4,7)<Rational(7,8)<(6+lo)/11<(6+hi)/11<Rational(15,16)<1<2
    X=[Z,a,b]
    h=[Z,ha,hb]
    qv=[Z,Z,Z]
    rows=[[Z],[a/co(2),a/co(2)],
          [J(p,b)+hb*co(p.nth(2))for p in card(X)]]
    for i,y in enumerate(sites[1:],1):
        my=qs[i]
        W=[J(p,y)+my*Pval(G(p),y)for p in card(sites[:i+1])]
        rows.append([W[0],my*(Lr+y-r),my*beta*(y-r)]+W[1:])
        X.append(y); h.append(Z); qv.append(my)
    # An actual new row at the same clock, not an alias.
    w=[J(p,O)for p in card(sites)]
    assert dot(w,qs)==dot(w,[y*q for y,q in zip(sites,qs)])==Z
    rows.append([w[0],Z,Z]+w[1:]+[Z])
    X.append(O); h.append(Z); qv.append(Z)
    assert X[6]==X[7]==O and qv[6]==co(Rational(1,35)) and qv[7]==Z
    # A ninth physical row returns to the dirty regime at a fresh real clock.
    y,m=co(Rational(15,16)),co(Rational(825,401408))
    assert y not in X and m and (m-Pval(P,y))
    assert (
        Pval(C5,y)*(Pval(Tb-E,y)-m*Pval(U-D,y))+
        (y-O)*(m-Pval(P,y))*(Pval(Q5,y)+m*Pval(M,y))==Z
    )
    W=[J(p,y)+m*Pval(G(p),y)for p in card(sites+[y])]
    before=dot(W,qs+[m])
    paid=(before-m*Pval(R0,y))/Pval(P,O)
    drow=[W[0],m*(Lr+y-r),m*beta*(y-r)]+W[1:4]+[W[4]-paid,paid,W[5]]
    rows.append(drow); X.append(y); h.append(Z); qv.append(m)
    # One first pure row meets the required dirty quotient at its exact root.
    # Later pure rows pay the same high ratio by a genuine tap into that row.
    x0=co((9-sqrt(11))/14)
    kappa=co(Rational(-56,65))
    low11,hi11=Rational(33,10),Rational(17,5)
    assert 0<low11 and low11**2<11<hi11**2
    assert Rational(1,3)<(9-hi11)/14<(9-low11)/14<Rational(4,7)
    for ii,y in enumerate([x0,co(Rational(1,3)),co(Rational(7,8))]):
        assert y not in X
        ids=[0,3,4,5,6,7,8]+([9] if ii else [])
        clocks=[X[i]for i in ids]+[y]
        marks=[qv[i]for i in ids]+[Z]
        A=[[s**j for s in clocks] for j in range(6)]+[marks,[s*q for s,q in zip(clocks,marks)]]
        b0=[y**(j+1)/co(j+1)for j in range(6)]+[Z,Z]
        extra=[s*s*q-kappa*s**6 for s,q in zip(clocks,marks)]
        target=-kappa*y**7/co(7)
        if ii:
            A.append(extra); b0.append(target)
        w0=solve(A,b0)
        assert dot(extra,w0)==target
        if ii: assert w0[-2]!=Z  # actual causal tap to the post-ninth pure donor
        a0=[Z]*(len(X)+1)
        for j,q in zip(ids+[len(X)],w0):a0[j]=q
        rows.append(a0); X.append(y); h.append(Z); qv.append(Z)

    assert all(len(row)==i+1 for i,row in enumerate(rows))
    act=lambda v:[dot(row,v)for row in rows]
    cpower=lambda d:[y**d for y in X]
    Ah=act(h)
    Ach=act([y*q for y,q in zip(X,h)])
    assert act(cpower(0))==X
    assert act(X)==[y*y/co(2)for y in X]
    assert [s-y**3/co(3)for s,y in zip(act(cpower(2)),X)]==h
    for j in range(3,len(X)):
        assert Ah[j]==amp*qv[j]
        assert Ach[j]==qv[j]*(
            a*ha*(Lr+X[j]-r)+b*hb*beta*(X[j]-r))
        assert all([act(cpower(k))[j]==X[j]**(k+1)/co(k+1)+qv[j]*(
                Pval(G(pto(t**k)),X[j])+L(pto(t**k),X[j]))for k in range(6)])
        assert act(qv)[j]==qv[j]*Pval(R0,X[j])
        assert act([x*f for x,f in zip(X,qv)])[j]==qv[j]*Pval(R1,X[j])
    assert len(set(X))==11 and sum(u==O for u in X)==2
    pure=tuple(i+1 for i,(g,q) in enumerate(zip(h,qv))if not g and not q)
    assert pure==(1,8,10,11,12)
    basis=[cpower(d)for d in range(8)]+[h,[x*g for x,g in zip(X,h)],qv,[x*q for x,q in zip(X,qv)]]
    assert rank(basis)==12
    f2=[u*u*q for u,q in zip(X,qv)]
    f3=[u*u*u*q for u,q in zip(X,qv)]
    hc=[h,[u*q for u,q in zip(X,h)],qv,[u*q for u,q in zip(X,qv)],f2,f3]
    idx=[3,4,5,6,8]
    pol=prod((lin(X[i])for i in idx),start=P1)
    sheaf=lambda v:sum((v[i]/(qv[i]*Pval(pol.diff(),X[i]))for i in idx),Z)
    rho6=[a-x**7/co(7)for a,x in zip(act(cpower(6)),X)]
    af2=act(f2)
    assert sheaf(rho6)==co(Rational(-65,33))
    assert sheaf(af2)==co(Rational(56,33))
    assert rho6[9]!=Z and all(af2[i]==kappa*rho6[i] for i in (0,7,9,10,11))
    assert rank(hc)==6 and rank(hc+[rho6])==rank(hc+[rho6,af2])==7
    dd=[a-kappa*r for a,r in zip(af2,rho6)]
    isupp=[1,2,3,4,5,6]
    alpha=solve([[v[i]for v in hc]for i in isupp],[dd[i]for i in isupp])
    assert [dot(alpha,v)for v in zip(*hc)]==dd
    return locals()


def census(d):
    X,h,qs,rows=d["X"],d["h"],d["qv"],d["rows"]
    @lru_cache
    def size(T):return 1+sum(map(size,T))
    @lru_cache
    def gam(T):return size(T)*prod(map(gam,T))
    @lru_cache
    def trees(k):
        if k==1:return ((),)
        U=[T for g in range(1,k)for T in trees(g)]
        return tuple(F for n in range(1,k)
                     for F in combinations_with_replacement(U,n)
                     if sum(map(size,F))==k-1)
    @lru_cache
    def phi(T):
        return tuple(prod((dot(row,phi(ch))for ch in T),start=O)for row in rows)
    def mul(a,b):return [i*j for i,j in zip(a,b)]
    cap={1:[],2:[],3:[],4:[h],5:[h,mul(X,h),qs],
         6:[h,mul(X,h),qs,mul(X,qs)],7:[h,mul(X,h),qs,mul(X,qs),mul(X,mul(X,qs))]}
    acc=[]
    for k in range(1,8):
        for T in trees(k):
            c=phi(T)
            v=[u-x**(k-1)/co(gam(T)//k)for u,x in zip(c,X)]
            assert all(v[j-1]==Z for j in d["pure"])
            acc.append(v)
        assert rank(acc)==len(cap[k])==rank(cap[k]+acc)
    return len(acc)

def exact_first_quiet_gate():
    """Raw two-tap symbolic solve; no use of the prescribed rank-loss clock."""
    P=t*(t**3-Rational(12,7)*t**2+Rational(6,7)*t-Rational(4,35))
    C=t*(t-1)*(7*t-4)*(11*t*t-12*t+2)/77
    d,m=Rational(15,16),Rational(825,401408)
    delta=m-P.subs(t,d)
    J=lambda x:Poly(x,t,domain=QQ).integrate().as_expr()
    E,Tb=J(P),J(t*P)
    A=Matrix([[C.subs(t,d), C],[(d-1)*delta, -(t-1)*P]])
    pole=42*t**3-73*t*t+37*t-5
    F=14*t*t-18*t+5
    assert cancel(A.det()-13161*t*(t-1)*pole/989069312)==0
    assert Poly(pole,t).gcd(Poly(F,t)).degree()==0
    a_d,a_x=[cancel(v)for v in A.inv()*Matrix([J(C), E-Tb])]
    rho=d*C.subs(t,d)*a_d+t*C*a_x-J(t*C)
    al=J(t*(t-1)*P)+rho+d*(d-1)*delta*a_d-t*(t-1)*P*a_x
    assert cancel(65*al+56*rho-2*t**3*(t-1)**3*F**2/(7*pole))==0
    assert Poly(factor(rho).as_numer_denom()[0],t).gcd(Poly(F,t)).degree()==0

if __name__=="__main__":
    exact_first_quiet_gate()
    d=fixture()
    print("12 physical clocks:",[out(x)for x in d["X"]])
    print("literal cubic anchor heights:",out(d["ha"]),out(d["hb"]))
    print("original co-site marks:",[out(d["qv"][k])for k in (6,7)])
    print("separated ninth original mark:",out(d["m"]))
    print("actual pure physical rows:",d["pure"])
    print("square P7 + F6 feature rank: 12")
    print("unsquared determinant and exact squared rank-loss numerator: verified")
    print("true density precursor rank after two added actions: 7")
    print("original coefficients of A(c^2 q)+56 rho6/65 in (h,ch,q,cq,c^2q,c^3q):",list(map(out,d["alpha"])))
    print("cumulative original profile ranks F3,...,F7: (0, 1, 3, 4, 5)")
    print("original rooted profiles checked through size seven:",census(d))
