#!/usr/bin/env python3
"""Independent two-control exact physical head for the late-helper fold."""
from fractions import Fraction
from math import prod
from types import SimpleNamespace
from sympy import CRootOf, Poly, QQ, Rational as R, oo, symbols
from sympy import Matrix
Y,U,Z,S,T,A0=symbols("Y U Z S T A0")
P3=Poly(Y**3-S*Y**2+T*Y-A0,Y)
m0=Poly(-S*Y**2/20+R(2,15)*T*Y-R(3,10)*A0,Y)
m1=Poly(Y**4/6-S*Y**3/5+T*Y**2/4-A0*Y/3,Y).rem(P3)
my=(Poly(Y,Y)*m0).rem(P3)
Jdet=Matrix([[f.nth(i) for f in (m0,my,m1)]for i in range(3)]).det()
assert (Jdet+A0*(9*A0*(S**2-2*T)-S*T**2)/21600).expand()==0

sr=1+U+Z
tr=U+Z+U*Z
pr=U*Z
Shape=9*pr*(sr**2-2*tr)-sr*tr**2

def mkfield(u, Br):
    global E,x,I,O,n,B
    f=Poly(Shape.subs(U,u),Z,domain=QQ)
    assert f.is_irreducible and f.count_roots(*Br)==1
    assert f.eval(Br[0])*f.eval(Br[1])<0
    j=f.count_roots(-oo,Br[0])
    E=QQ.algebraic_field(CRootOf(f.as_expr(),j))
    x=Poly(Y,Y,domain=E)
    I,O=E.one,E.zero
    n=lambda a:E.from_sympy(R(a))
    B=f.refine_root(*Br,eps=R(1,10**30))
    return E.unit
con=lambda a:Poly.from_dict({(0,):a},Y,domain=E)
def ev(f,t):
    a=O
    for q in f.rep.to_list(): a=a*t+q
    return a
def cf(f,i): return f.rep.nth(i)
def J(f): return f.integrate()
def ft(xs,ys):
    assert len(xs)==len(set(xs))==len(ys)
    return sum((prod(((x-con(v)).mul_ground(I/(u-v)) for v in xs if v!=u),start=con(I)).mul_ground(a)
                for u,a in zip(xs,ys)),con(O))
def dot(a,b): return sum((x*y for x,y in zip(a,b)),O)
def bd(a,l,h):
    lo=hi=Fraction(0)
    bl,br=map(lambda x:Fraction(str(x)),B)
    for c in a.to_list():
        p=[lo*bl,lo*br,hi*bl,hi*br]
        lo,hi=min(p)+Fraction(str(c)),max(p)+Fraction(str(c))
    assert Fraction(l)<lo<=hi<Fraction(h),(l,float(lo),float(hi),h)
def lin(a,b):
    a=[[*row,t] for row,t in zip(a,b)]
    assert len(a)==len(b) and all(len(row)==len(b)+1 for row in a)
    for j in range(len(b)):
        i=next(i for i in range(j,len(b)) if a[i][j])
        a[i],a[j]=a[j],a[i]
        d=a[j][j]
        a[j]=[c/d for c in a[j]]
        for i in range(len(b)):
            if i!=j:
                p=a[i][j]
                a[i]=[s-p*t for s,t in zip(a[i],a[j])]
    return [a0[-1] for a0 in a]

def fixture(r0,u0,Br,report=False):
    z=mkfield(u0,Br)
    r,u=n(r0),n(u0)
    ss,tt,pp=1+u+z,u+z+u*z,u*z
    assert not (9*pp*(ss**2-2*tt)-ss*tt**2)
    sg=Poly(Shape.diff(Z).subs(U,u0),Z,domain=E)
    su=Poly(Shape.diff(U).subs(U,u0),Z,domain=E)
    assert ev(sg,z) and ev(su,z)
    delta=ss*ss-3*tt
    assert delta
    slope=(4*tt-ss*ss)/(20*delta)
    assert slope
    int0=-ss*tt/(60*delta)
    w=-int0/slope
    assert len(set([O,I,r,u,z,w]))==6
    ell=3*(r-1)*(r-2)
    assert r and r-I and r-u and r-2*u and 2*r-u
    hr=r**3/(36*(r-1))
    hu=-u**3*(2*r-u)/(36*(r-1)*(r-2*u))
    Mb=x*(x-1)*(x-con(u))
    M=Mb*(x-con(r))
    ar=Mb*(x-con(z))
    tau=hu/(u*ev(ar.diff(),u))
    assert tau
    beta=tau*ev(ar.diff(),I)
    hz=tau*z*ev(ar.diff(),z)
    assert beta and hz
    ht=2*beta
    Ar=ev(ar,r); assert Ar
    alpha=(hr-tau*ev((x*ar).diff(),r))/Ar
    pz=(x*ar).diff().mul_ground(tau)+ar.mul_ground(alpha)
    ep=cf(pz,4)
    p=pz-M.mul_ground(ep)
    assert p.degree()<=3
    assert [ev(pz,t) for t in [O,r,u,I,z]]==[O,hr,hu,beta,hz]
    assert [ev(p,t) for t in [O,r,u,I]]==[O,hr,hu,beta]
    R1=(x-con(w)).mul_ground(slope/tau)
    R2=ft([u,I,w],[ev(J(x*ar),u)/hu,ev(J(x*ar),I)/beta,O])
    for q,hh in [(u,hu),(I,beta),(z,hz)]:
        assert ev(J(ar),q)==hh*ev(R1,q)
        assert ev(J(x*ar),q)==hh*ev(R2,q)
    K=ft([u,I],[-ev(J(M),u)/hu,-ev(J(M),I)/beta])
    assert ev(K,w)
    B0=-R2+R1.mul_ground(r)
    L=B0+K.mul_ground(z)
    P=K+con(ell*(1+r+u))
    C=L+P.mul_ground(1+r+u)-con(ell*(r+u+r*u))
    T=lambda f:con(ell*cf(f,3))+P.mul_ground(cf(f,4))+C.mul_ground(cf(f,5))
    E0=lambda f:6*((ev(f,O)+ev(f,I))/2-ev(J(f),I))
    assert T(M)==K and T(x*M)==L
    hull=M*(x-con(z))
    assert T(hull)==B0 and not ev(T(hull),w)
    for a,h in [(u,hu),(I,beta),(z,hz)]:
        assert not (ev(J(hull),a)+h*ev(T(hull),a))
    k=((x-con(w))*pz).rem(hull)
    assert k==(x-con(w))*p+M.mul_ground(ep*(z-w))
    K2=-R2.mul_ground(6*tau)+R1.mul_ground(ep*r-alpha*w)
    for q,hh in [(u,hu),(I,beta),(z,hz)]:
        assert ev(J(pz),q)==hh*alpha*ev(R1,q)
        assert ev(J(k),q)==hh*ev(K2,q)
    Q1=T(pz)-con(3*ht)+R1.mul_ground(alpha)
    Q2=T(k)-con(3*ht*(1-w))+K2
    Qv=T(ar)+R1
    assert Q1.degree()<=1 and Q2.degree()==2 and Qv.degree()<=1
    if r0==R(1,2) and u0==R(1,5):
        c=Poly(83835*Z**3+43416*Z**2-1440*Z-320,Z,domain=E)
        assert not ev(c,beta)
        assert w==n("239085/10792")*beta**2+n("32679/2698")*beta-n("283/4047")
        assert z==-n("1035/16")*beta**2-n("111/4")*beta+n("34/9")
    # Chronology: the separately live first and returned traps
    # precede both the fresh proper and the actual raw zero helper.
    yy=[O,I,r,u,I,z]
    h=[O,O,hr,hu,ht,hz]
    g=[O,I/6,O,O,-I/6,O]
    power=lambda j:[t**j for t in yy]
    tar=lambda y,g,h,f:ev(J(f),y)+g*E0(f)+h*ev(T(f),y)
    def active(i,js,marked=False):
        W=[power(j)[:i] for j in js]
        v=[tar(yy[i-1],g[i-1],h[i-1],x**j) for j in js]
        if marked:
            W.append(g[:i]); v.append(h[i-1]+g[i-1]/2)
        row=lin(W,v)
        assert all(dot(row,d)==q for d,q in zip(W,v))
        return row
    A=[[O],[I/2,I/2],active(3,range(3)),active(4,range(4)),
       active(5,range(4),True),active(6,range(5),True)]
    assert [len(q) for q in A]==list(range(1,7)) and A[4][-1] and A[5][-1]
    arow=lin([power(j) for j in range(5)]+[g],[O,O,O,ell,ev(P,w),I])
    assert [dot(arow,power(j)) for j in range(6)]==[ev(T(x**j),w) for j in range(6)]
    assert dot(arow,g)==I
    b0=[n(j)for j in [1,-2,3,-4,-2,5,0]]
    aa=I/4
    YR=[*yy,w]
    H=[a*b for a,b in zip(b0,h)]+[I]
    G=[a*b for a,b in zip(b0,g)]+[O]
    M0=[[O]*7 for _ in range(7)]
    for i,row in enumerate(A):
        for j,a0 in enumerate(row):
            M0[i][j]=aa*b0[i]*a0/b0[j]
    for j,a0 in enumerate(arow):M0[6][j]=aa*a0/b0[j]
    assert not b0[6] and not M0[6][6] and M0[6][2] and M0[6][5]
    assert all(not M0[i][j] for i in range(7) for j in range(i+1,7))
    act=lambda qq:[dot(a,qq)/aa for a in M0]
    assert [a-g0/2 for a,g0 in zip(act(G),G)]==H
    assert b0[1]==b0[4]==n(-2) and not G[1]+G[4] and H[1]+H[4]==b0[4]*ht
    assert all(aa*y not in [I,n("2/3"),n("1/3")] for y in YR)
    errs=[]
    for j in range(6):
        DJ=[dot(a,[b*(aa*y)**j for b,y in zip(b0,YR)])-b*(aa*y)**(j+1)/(j+1)
            for a,b,y in zip(M0,b0,YR)]
        target=[aa**(j+1)*(gg*E0(x**j)+hh*ev(T(x**j),y)) for gg,hh,y in zip(G,H,YR)]
        f=[a-b for a,b in zip(DJ,target)]
        if j<=3:
            assert not any(f)
        else:
            assert all(not f[i] for i in [0,1,3,4,5,6])
            aa0=-(ev(J(M),r)+hr*ev(K,r))
            aa1=-(ev(J(x*M),r)+hr*ev(L,r))
            assert f[2] and f[2]==aa**(j+1)*b0[2]*(aa0 if j==4 else aa1+(1+r+u)*aa0)
        assert DJ[1]+DJ[4]==aa**(j+1)*H[4]*ev(T(x**j),I)
        errs.append(f)
    # Raw physical mark inputs.  The scalar representative is an
    # identity on active donors, not a change to the physical pair.
    tilted=[act([h*(y-w)**j for y,h in zip(YR,H)]) for j in range(3)]
    for j,q in enumerate([Q1,Q2]):
        assert tilted[j][1]+tilted[j][4]==H[4]*ev(q,I)
        assert all(tilted[j][i]==H[i]*ev(q,YR[i]) for i in [0,3,5,6])
    for j in range(3):
        f=((x-con(w))**j*pz).rem(hull)
        assert tilted[j][6]==ev(T(f),w)-3*ht*(1-w)**j
        assert tilted[j][5]==b0[5]*(ev(J(f),z)+hz*(ev(T(f),z)-3*ht*(1-w)**j))
    for i,row in enumerate(M0):
        for j,a0 in enumerate([tilted[0][i],tilted[1][i]+w*tilted[0][i],
                                tilted[2][i]+2*w*tilted[1][i]+w*w*tilted[0][i]]):
            assert dot(row,[h*y**j for y,h in zip(YR,H)])==aa*a0
    # The future second r column is causally zero at all seven rows.
    # Consequently its real vertical image uses the literal first r column.
    vr=[row[2]*b0[2]*Ar/aa for row in M0]
    assert vr[1]+vr[4]==H[4]*ev(Qv,I)
    assert all(vr[i]==H[i]*ev(Qv,YR[i]) for i in [0,3,5,6])
    if report:
        print("r=%s u=%s: exact signed seven, 42 D and 21 marked original checks plus raw r-column grade."%(r0,u0))
    return SimpleNamespace(**locals())

if __name__=="__main__":
    print("Symbolic determinant identity gives the quadratic primitive remainder under the actual symmetric cubic.")
    fixture(R(1,2),R(1,5),(R(".58832"),R(".58833")),True)
    fixture(R(3,7),R(1,5),(R(".58832"),R(".58833")),True)
    fixture(R(1,2),R(3,16),(R(".56486"),R(".56488")),True)
    print("The r move and u move are distinct actual controls; no signed scalar rule or next physical row is asserted.")
