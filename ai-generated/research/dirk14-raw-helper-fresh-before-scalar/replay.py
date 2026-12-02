#!/usr/bin/env python3
"""Outward real scalar attachment and actual moved seven-position raw head."""
from functools import reduce
from itertools import permutations
from operator import mul
from sympy import CRootOf, Poly, QQ, Rational as R, oo, symbols
from flint import arb, arb_mat, arb_poly, ctx
from fractions import Fraction
ctx.dps=220
X,T,Z=symbols("X T Z")
f=Poly(45*Z**3-276*Z**2+157*Z-6,Z,domain=QQ)
Br=(R(".58832"),R(".58833")); assert f.count_roots(*Br)==1
i=f.count_roots(-oo,Br[0]); assert i==1
E=QQ.algebraic_field(CRootOf(f.as_expr(),i)); z=E.unit
O,I=E.zero,E.one
n=lambda a:E.from_sympy(R(a))
u=n("1/5")
s,t,p=1+u+z,u+z+u*z,u*z
delta=s*s-3*t
a=(4*t-s*s)/(20*delta)
b=-s*t/(60*delta)
w=-b/a
aslope,bint=a,b
S=E.poly_ring(T); e=S.gens[0]
def gd(x): return S.ring.ground_new(x)
def con(x): return Poly.from_dict({(0,):x},X,domain=S)
XX=Poly(X,X,domain=S)
B0=[XX,XX-con(e*u),XX-con(e),XX-con(e*z)]
old=[XX-con(gd(n(x))) for x in [1,"2/3","1/3"]]
Pr=lambda x: reduce(mul,x,con(S.one))
B=Pr(B0+old)
def J0(f,k):return sum((p/gd(n(i[0]+k+1)) for i,p in f.rep.to_dict().items()),S.zero)
mom=[[J0(B,k+j)for j in range(5)]for k in range(3)]
ys=[O,u,I,z]
def C0(i,j):
    h=(ys[i]-w)
    for a in range(4):
        if a!=i:h*=ys[i]-ys[a]
    return J0(Pr([a for k,a in enumerate(B0)if i!=k]+old),j)*h
A=mom+[[C0(i,j)-C0(1,j)for j in range(5)]for i in [2,3]]
def det(A):
    d=S.zero; r=len(A)
    for p in permutations(range(r)):
        x=reduce(mul,(A[i][p[i]]for i in range(r)),S.one)
        if sum(p[i]>p[j]for i in range(r)for j in range(i+1,r))%2:d-=x
        else:d+=x
    return d
m=Poly.from_dict(det(A).to_dict(),T,domain=E)
br=f.refine_root(*Br,eps=R(1,10**160)); bd=arb(str((br[0]+br[1])/2),str((br[1]-br[0])/2))
def ar(x):
    y=arb(0)
    for c in x.to_list():y=y*bd+arb(str(c))
    return y
def asnum(P,x):
    y=arb(0)
    for c in P.rep.to_list(): y=y*x+ar(c)
    return y
def ball(l,h):
    l,h=Fraction(l),Fraction(h)
    return arb(str((l+h)/2),str((h-l)/2))
def sn(a):
    if a>0:return 1
    if a<0:return -1
    raise AssertionError(("outward sign not strict",a))
def isolate(f,l,h,steps):
    l,h=Fraction(l),Fraction(h)
    assert sn(f(arb(str(l))))==-sn(f(arb(str(h))))
    sn(f.derivative()(ball(l,h)))
    sl=sn(f(arb(str(l))))
    for _ in range(steps):
        m=(l+h)/2
        if sn(f(arb(str(m))))==sl:l=m
        else:h=m
    return ball(l,h)
def absp(f):
    return arb_poly([ar(a) for a in reversed(f.rep.to_list())])
def sb(p,eta):
    v=arb(0)
    for (j,),c in p.terms():v+=ar(c)*eta**j
    return v
def near(x):
    assert x.is_finite() and 0 in x and abs(x)<arb("1e-42"),x
def dot(a,b):return sum((x*y for x,y in zip(a,b)),arb(0))
def ls(M,t):
    Q=arb_mat(M)
    sn(Q.det())
    y=Q.solve(arb_mat([[q]for q in t]))
    return [y[i,0]for i in range(len(t))]
def pr(xs):
    out=arb_poly([1])
    for a in xs:out*=a
    return out
def ft(Y,xs,vs):
    f=arb_poly([])
    for i,a in enumerate(xs):
        q=arb_poly([vs[i]])
        for j,b in enumerate(xs):
            if j!=i:q*= (Y-b)*(1/(a-b))
        f+=q
    return f
def comp(q,Y):
    v=arb_poly([])
    for a in reversed(q.coeffs()):v=v*Y+a
    return v
def chkshape():
    assert not (9*p*(s*s-2*t)-s*t*t)
    assert w and a
    assert m.degree()==6
    f1=m.factor_list()[1]
    assert [(a.degree(),r)for a,r in f1]==[(1,1),(5,1)]

def main(report=True):
    chkshape()
    eta=isolate(absp(m),"0.8680144463","0.8680144464",200)
    if report: print("Exact degree-six scalar determinant and strict separated real scale root.")
    # Four rows give the monic quartic by a live linear solve.
    # At det=0 the fifth row is an exact consequence, not an
    # equality inferred from a small floating residual.
    AA=[[sb(p,eta) for p in q]for q in A]
    co=ls([q[:4]for q in AA[:4]],[-q[4]for q in AA[:4]])
    for q in AA:near(dot(q,[*co,arb(1)]))
    Q=arb_poly([*co,arb(1)])
    boxes=[(".05443",".05445"),(".25925",".25927"),
           (".76910",".76913"),(".95731",".95734")]
    extra=[isolate(Q,a,b,165)for a,b in boxes]
    # For the actual physical first proper use the second quartic root.
    R0,R1=extra[1],extra[0]
    R2,R3=extra[2],extra[3]
    U0,U1,U2=ar(u),arb(1),ar(z)
    X0,Xu,Xt,Xz=arb(0),eta*U0,eta,eta*U2
    W=ar(w); Xw=eta*W
    old0,old1,first_forward=map(arb,["1","2/3","1/3"])
    nodes=[X0,Xu,Xt,Xz,*extra,old0,old1,first_forward]
    for i,a in enumerate([*nodes,Xw]):
        for b in [*nodes,Xw][:i]:
            assert abs(a-b)>arb(".001")
    Y=arb_poly([0,1])
    L=pr([Y-a for a in nodes])
    Wgt=[]
    for i,a in enumerate(nodes):
        q=pr([Y-b for j,b in enumerate(nodes) if j!=i])
        sn(q(a))
        Wgt.append(q.integral()(1)/q(a))
        sn(Wgt[-1])
    for k in range(14):near(dot(Wgt,[x**k for x in nodes])-arb(1)/(k+1))
    RR=R0/eta
    assert RR>arb(".298") and RR<arb(".300")
    for a in [RR,RR-1,RR-U0,RR-2*U0,2*RR-U0,RR-U2,RR-W]:sn(a)
    hr=RR**3/(36*(RR-1))
    hu=-U0**3*(2*RR-U0)/(36*(RR-1)*(RR-2*U0))
    sn(hr);sn(hu)
    f=pr([Y,Y-U0,Y-1,Y-U2]); df=f.derivative()
    tau=hu/(U0*df(U0))
    be=tau*df(1); hz=tau*U2*df(U2)
    ht=2*be
    sn(be);sn(hz)
    ell=3*(RR-1)*(RR-2)
    # Original H-cardinals, including the genuine raw helper.
    def ratio_u(i,h):
        x,b=nodes[i],Wgt[i]
        return (x-Xw)*h*L.derivative()(x)*b/x
    A0=ratio_u(1,hu)
    sn(A0)
    near(ratio_u(2,be)-A0)
    near(ratio_u(3,hz)-A0)
    partial=[X0,Xu,Xt,Xz,*extra,first_forward,Xw]
    psi=pr([Y-a for a in partial]); B2=(Y-old0)*(Y-old1)
    def hp(x):
        d=B2(x)*psi.derivative()(x)
        sn(d)
        return A0*x/d
    xi=hp(Xw);sn(xi)
    near(hp(Xu)-Wgt[1]*hu)
    near(hp(Xt)-Wgt[2]*be)
    near(hp(Xz)-Wgt[3]*hz)
    hr_return=2*hp(R0)/Wgt[5]-hr
    sn(hr_return);sn(hr_return-hr)
    if report:
        print("Four live real quartic roots; all eleven signed scalar weights live and all fourteen original scalar moments checked.")
        print("True u, pooled trap and fresh-z H cardinals agree; nonzero helper amplitude and a distinct actual r-return height are available.")
    # Rebuild the literal seven established by the independently
    # proved universal moving construction, at these scoped actual
    # real clocks and with the actual scalar-rule signed weights.
    pz=(Y*f).derivative()*tau+f*((hr-tau*(Y*f).derivative()(RR))/f(RR))
    ep=pz[4]
    M=pr([Y,Y-1,Y-U0,Y-RR])
    p0=pz-ep*M
    lob=-ar(bint)/ar(aslope)
    near(lob-W)
    R_1=(Y-W)*(ar(aslope)/tau)
    R_2=ft(Y,[U0,U1,W],[(Y*f).integral()(U0)/hu,(Y*f).integral()(1)/be,arb(0)])
    for x,h in [(U0,hu),(U1,be),(U2,hz)]:
        near(f.integral()(x)-h*R_1(x));near((Y*f).integral()(x)-h*R_2(x))
    K=ft(Y,[U0,U1],[-M.integral()(U0)/hu,-M.integral()(1)/be])
    sn(K(W))
    P=K+ell*(1+RR+U0)
    B_0=-R_2+RR*R_1
    LM=B_0+U2*K
    C=LM+(1+RR+U0)*P-ell*(RR+U0+RR*U0)
    T=lambda f:ell*f[3]+P*f[4]+C*f[5]
    EB=lambda f:6*((f(0)+f(1))/2-f.integral()(1))
    def tar(x,g,h,f):return f.integral()(x)+g*EB(f)+h*T(f)(x)
    w0=arb(0);one=arb(1)
    yy=[w0,one,RR,U0,one,U2]
    hh=[w0,w0,hr,hu,ht,hz]
    gs=[w0,one/6,w0,w0,-one/6,w0]
    targets=lambda j:[t**j for t in yy]
    def arow(i,js,g=False):
        Mx=[targets(j)[:i]for j in js]
        ts=[tar(yy[i-1],gs[i-1],hh[i-1],Y**j)for j in js]
        if g:Mx.append(gs[:i]);ts.append(hh[i-1]+gs[i-1]/2)
        return ls(Mx,ts)
    rows=[[w0],[one/2,one/2],arow(3,range(3)),arow(4,range(4)),
          arow(5,range(4),True),arow(6,range(5),True)]
    rr=ls([targets(j)for j in range(5)]+[gs],[w0,w0,w0,ell,P(W),one])
    sn(rows[4][-1]);sn(rows[5][-1]);sn(rr[2]);sn(rr[5])
    aw=[Wgt[0],Wgt[2]/2,Wgt[5]/2,Wgt[1],Wgt[2]/2,Wgt[3],w0]
    Yfull=[*yy,W]
    H=[*[b*h for b,h in zip(aw,hh)],xi]
    G=[*[b*g for b,g in zip(aw,gs)],w0]
    raw=[[w0]*7 for _ in range(7)]
    for i,s in enumerate(rows):
        for j,v in enumerate(s):raw[i][j]=eta*aw[i]*v/aw[j]
    for j,v in enumerate(rr):raw[6][j]=eta*xi*v/aw[j]
    def act(v):return [dot(x,v)/eta for x in raw]
    for a,b,c in zip(act(G),G,H):near(a-b/2-c)
    near(G[1]+G[4]); near(H[1]+H[4]-hp(Xt))
    for j in range(6):
        d=[dot(a,[b*(eta*y)**j for b,y in zip(aw,Yfull)])-b*(eta*y)**(j+1)/(j+1)
           for a,b,y in zip(raw,aw,Yfull)]
        t=[eta**(j+1)*(g*EB(Y**j)+h*T(Y**j)(x))for g,h,x in zip(G,H,Yfull)]
        for i,(a,b) in enumerate(zip(d,t)):
            if i==2 and j>=4:sn(a-b)
            else:near(a-b)
        near(d[1]+d[4]-eta**(j+1)*hp(Xt)*T(Y**j)(1))
    alpha=ep-5*tau
    Q1=T(pz)-3*ht+alpha*R_1
    k=(Y-W)*p0+ep*(U2-W)*M
    Q2=T(k)-3*ht*(1-W)-6*tau*R_2+(ep*RR-alpha*W)*R_1
    Qv=T(f)+R_1
    sh=[act([h*(y-W)**j if i<6 or j==0 else w0 for i,(h,y) in enumerate(zip(H,Yfull))])for j in range(3)]
    for j,q in enumerate([Q1,Q2]):
        near(sh[j][1]+sh[j][4]-hp(Xt)*q(1))
        for i in [0,3,5,6]:near(sh[j][i]-H[i]*q(Yfull[i]))
    for i,d in enumerate(raw):
        for j,c in enumerate([sh[0][i],sh[1][i]+W*sh[0][i],sh[2][i]+2*W*sh[1][i]+W*W*sh[0][i]]):
            near(dot(d,[h*y**j for h,y in zip(H,Yfull)])-eta*c)
    QT=[a[2]*aw[2]*f(RR)/eta for a in raw]
    near(QT[1]+QT[4]-hp(Xt)*Qv(1))
    for i in [0,3,5,6]:near(QT[i]-H[i]*Qv(Yfull[i]))
    if report:
        print("Literal moved first seven, 42 original D0..D5, 21 marked inputs and the transported r-column all checked at the true signed masses.")
        print("Only scalar attachment and the existing seven physical rows are claimed; no chronological eighth, old restore, or order claim.")
    return locals()

if __name__=="__main__":
    main()
