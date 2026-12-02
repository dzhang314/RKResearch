"""Two actual early-return height/tap pencils, including their original polar equations."""
#!/usr/bin/env python3
from sympy import CRootOf, Poly, QQ, Rational as R, cancel, fraction, oo, resultant, symbols
from types import SimpleNamespace
Y,U=symbols("Y U")
def cs(f):return cancel(f)
def ev(f,x):return f.subs(Y,x)
def J(f):return sum(c*Y**(a[0]+1)/(a[0]+1) for a,c in Poly(f,Y).terms())
def lin(x,y,a,b):return a+(b-a)*(Y-x)/(y-x)
def interp(xs,b):
    z=0
    for x,a in zip(xs,b):
        c=a
        for y in xs:
            if x!=y: c*= (Y-y)/(x-y)
        z+=c
    return z

def shape(r,u):
    ell=3*(r-1)*(r-2)
    hr=r**3/(36*(r-1))
    hu=-u**3*(2*r-u)/(36*(r-1)*(r-2*u))
    Mb=Y*(Y-1)*(Y-u)
    M=Mb*(Y-r)
    Ku=cs(-ev(J(M),u)/hu)
    assert Ku
    ga=cs(-ev(J(M),1)/Ku)
    h=symbols("h")
    p0=cs(interp([0,r,u,1],[0,hr,hu,h]))
    f=cs(ga*ev(J(p0),u)-hu*ev(J(p0),1))
    assert cs(f.diff(h))
    b=cs(-f.subs(h,0)/f.diff(h))
    assert b and cs(ga-b)
    w=cs((ga*u-b)/(ga-b))
    assert all(cs(w-x) for x in [0,1,r,u])
    p=cs(p0.subs(h,b))
    K=cs(Ku*(Y-w)/(u-w))
    L=cs(interp([u,1,w],[-ev(J(Y*M),u)/hu,-ev(J(Y*M),1)/b,0]))
    assert not cs(ev(J(M),1)+b*ev(K,1))
    P=cs(K+ell*(1+r+u))
    C=cs(L+(1+r+u)*P-ell*(r+u+r*u))
    H0=cs(ev(J(p),u)/(hu*(u-w)))
    assert not cs(ev(J(p),1)-b*(1-w)*H0)
    k=(Y-w)*p
    Th=cs(lin(u,1,ev(J(k),u)/(hu*(u-w)),ev(J(k),1)/(b*(1-w))))
    Ga=cs(lin(u,1,ev(J(Mb),u)/(hu*(u-w)),ev(J(Mb),1)/(b*(1-w))))
    D=cs(L-Y*K)
    N=cs(Y*J(M)-J(Y*M))
    F=cs(D**2*M*J(k)+(N-D*p)*(Y-w)*(D*J(M)+N*K)-N*D*M*(Y-w)*Th)
    T=cs(N*(Y-w)*(P.diff(Y)-(r-Y)*Ga)-D*(Y*J(Mb)-J(Y*Mb)))
    return SimpleNamespace(**locals())

def at_u(f,q):
    return Poly(fraction(cs(f))[0],U,domain=QQ).rem(q).is_zero
def nz_u(f,q):
    n,d=fraction(cs(f))
    assert not Poly(d,U,domain=QQ).rem(q).is_zero
    return not Poly(n,U,domain=QQ).rem(q).is_zero

def field(q):
    E=QQ.algebraic_field(CRootOf(q.as_expr(),0))
    Z,I=E.zero,E.one
    a=E.unit
    def p(f):
        n={}
        for (i,j),c in Poly(f,Y,U,domain=QQ).terms():
            n[i]=n.get(i,Z)+E.from_sympy(c)*a**j
        return Poly.from_dict({(i,):v for i,v in n.items()},Y,domain=E)
    def rf(f):
        n,d=fraction(cs(f))
        d=p(d)
        assert d.degree()==0 and d.rep.nth(0)
        return p(n).mul_ground(I/d.rep.nth(0))
    def ev(f,a):
        z=Z
        for v in rf(f).rep.to_list():
            z=z*a+v
        return z
    return E,rf,ev

def Pq(f):return Poly(f,U,domain=QQ).monic()
def case(r):
    I=shape(r,U)
    F,dF=fraction(cs(I.F/(Y**4*(Y-U)**2*(Y-1)**2*(Y-I.w)**2)))
    T,dT=fraction(cs(I.T/(Y**3*(Y-U)*(Y-1)*(Y-I.w))))
    assert Poly(F,Y).degree()==4 and Poly(T,Y).degree()==3
    assert not dF.has(Y) and not dT.has(Y)
    S=Poly(resultant(F,T,Y),U,domain=QQ)
    if r==R(1,2):
        qcoll=18*U**3-39*U**2+25*U-3
        qinf=12*U**3-36*U**2+33*U-7
        scalar_slope=R(3,2)
        qnull=None
        qp=None
        expected=[(2*U-3,2),(2*U-1,3),(U,4),(4*U-1,7),(U-1,10),
                  (6*U**2-15*U+10,2),(9*U**2-23*U+15,2),(qcoll,2),(qinf,7)]
    else:
        assert r==R(1,3)
        qcoll=33*U**3-88*U**2+55*U-4
        qinf=27*U**4-132*U**3+178*U**2-88*U+13
        qnull=9*U**2-20*U+10
        qp=43*U**3-144*U**2+150*U-50
        scalar_slope=R(7,9)
        expected=[(U,2),(5*U-4,2),(3*U-2,5),(6*U-1,7),(U-1,11),(qnull,2),
                  (6*U**2-U-3,3),(qcoll,2),(qp,2),(qinf,7)]
    qf={Pq(f).as_expr():m for f,m in expected}
    assert {q.monic().as_expr():m for q,m in S.factor_list()[1]}==qf

    def denfree(f):
        return Poly(fraction(cs(f))[0],U,domain=QQ).sqf_part().monic()
    if r==R(1,2):
        assert denfree(I.Ku)==Pq((4*U-1)*(6*U**2-15*U+10))
        assert denfree(I.f.diff(I.h))==Pq(U*(U-1)*(2*U-3))
    else:
        assert denfree(I.Ku)==Pq((6*U-1)*(9*U**2-20*U+10))
        assert denfree(I.f.diff(I.h))==Pq(U*(U-1)*(3*U-2)*(9*U-7))
    assert not cs(I.f.diff(I.h)).subs(U,scalar_slope)
    assert cs(I.f.subs(I.h,0)).subs(U,scalar_slope)
    # Any K(u)=0 would make K(Y) identically zero, since the genuine
    # zero helper label differs from u. The undivided returned trap
    # scalar then needs JM(1)=0.
    if qnull:
        assert at_u(I.Ku,Pq(qnull)) and nz_u(ev(J(I.M),1),Pq(qnull))
    excluded_geometry=U*(U-1)*(U-r)*(2*U-r)*(U-2*r)
    for q,k in S.factor_list()[1]:
        q=q.monic()
        if not q.count_roots(-oo,oo):
            continue
        if at_u(excluded_geometry,q):
            continue
        if q==Pq(U-scalar_slope):
            continue
        if qnull and q==Pq(qnull):
            continue
        for a in [I.Ku,I.f.diff(I.h),I.ga,I.b]:
            assert not at_u(fraction(cs(a))[1],q)
        assert nz_u(I.Ku,q) and nz_u(I.f.diff(I.h),q)
        if q==Pq(qinf):
            assert at_u(I.ga-I.b,q) and nz_u(I.b,q)
            continue
        if at_u(I.b,q):
            assert r==R(1,3) and q==Pq(6*U**2-U-3)
            continue
        if r==R(1,3) and q==Pq(5*U-4):
            assert at_u(I.ga,q) and nz_u(I.b,q)
            continue
        for a in [I.ga-I.b,I.w,I.w-1,I.w-r,I.w-U,dF,dT]:
            assert nz_u(a,q)
        E,p0,e0=field(q)
        g=p0(F).gcd(p0(T))
        assert g.degree()==1
        v=-g.rep.nth(0)/g.rep.nth(1)
        if q==Pq(qcoll):
            assert v==e0(r,v)
            continue
        assert qp and q==Pq(qp)
        assert all(v!=e0(a,v) for a in [0,1,r,U,I.w])
        assert not e0(I.D,v) and not e0(I.N,v) and e0(I.M,v)
        a=(v-e0(I.w,v))*(e0(I.P.diff(Y),v)-(e0(r,v)-v)*e0(I.Ga,v))
        b=-e0(Y*J(I.Mb)-J(Y*I.Mb),v)
        assert a and b
        h=-b/a
        m=e0(J(I.k),v)+(h-e0(I.p,v))/e0(I.M,v)*(v-e0(I.w,v))*(e0(J(I.M),v)+h*e0(I.K,v))
        m-=h*(v-e0(I.w,v))*e0(I.Th,v)
        assert m

case(R(1,2))
print("r=1/2: every real elimination factor is an original guard failure or the actual r collision.")
case(R(1,3))
print("r=1/3: all real factors fail a genuine guard, hit r, or force an incompatible original polar height.")
print("Both fixed-r moving-u pencils are closed in the specified early-trap-return raw frame.")
