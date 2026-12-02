#!/usr/bin/env python3
"""Actual signed late-helper head with both genuine lower high read transfers."""
from fractions import Fraction
from math import prod
from types import SimpleNamespace
from sympy import CRootOf, Poly, QQ, Rational as R, oo, symbols
Y,B0=symbols("Y B0")
Q=Poly(83835*B0**3+43416*B0**2-1440*B0-320,B0,domain=QQ)
B=(R(".09423"),R(".09424"))
assert Q.is_irreducible and Q.count_roots(*B)==1 and Q.eval(B[0])*Q.eval(B[1])<0
i=Q.count_roots(-oo,B[0]); assert i==2
E=QQ.algebraic_field(CRootOf(Q.as_expr(),i))
x=Poly(Y,Y,domain=E)
B=Q.refine_root(*B,eps=R(1,10**34))
I,O=E.one,E.zero
n=lambda a:E.from_sympy(R(a))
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

def fixture(report=False):
    r,u=n("1/2"),n("1/5")
    b=E.unit
    assert not ev(Q.set_domain(E),b) and ev(Q.diff().set_domain(E),b)
    w=n("239085/10792")*b*b+n("32679/2698")*b-n("283/4047")
    z=-n("1035/16")*b*b-n("111/4")*b+n("34/9")
    assert len(set([O,I,r,u,z,w]))==6
    bd(w,"1.26820","1.26821")
    bd(z,".58832",".58833")
    ell=3*(r-1)*(r-2)
    hr=r**3/(36*(r-1))
    hu=-u**3*(2*r-u)/(36*(r-1)*(r-2*u))
    ht=2*b
    Mb=x*(x-1)*(x-con(u))
    M=Mb*(x-con(r))
    p=ft([O,r,u,I],[O,hr,hu,b])
    V=ft([u,I],[ev(J(p),u)/hu,ev(J(p),I)/b])
    K=ft([u,I],[-ev(J(M),u)/hu,-ev(J(M),I)/b])
    bd(ev(K,w),".07256",".07258")
    eps=ev(V,w)/ev(K,w)
    bd(eps,"1.2390","1.2392")
    pz=p+M.mul_ground(eps)
    hz=ev(pz,z)
    bd(hz,"-.01584","-.01582")
    L=ft([u,I,w],[-ev(J(x*M),u)/hu,-ev(J(x*M),I)/b,z*ev(K,w)])
    P=K+con(ell*(1+r+u))
    C=L+P.mul_ground(1+r+u)-con(ell*(r+u+r*u))
    T=lambda f:con(ell*cf(f,3))+P.mul_ground(cf(f,4))+C.mul_ground(cf(f,5))
    E0=lambda f:6*((ev(f,O)+ev(f,I))/2-ev(J(f),I))
    assert T(M)==K and T(x*M)==L
    hull=M*(x-con(z))
    assert not ev(T(hull),w)
    assert not ev(J(hull)+T(hull).mul_ground(hz),z)
    # Three original mark equations in simple physical scalar
    # representations, not a numerical fit of four residuals.
    a=ev(J(pz),u)/(hu*(u-w))
    assert ev(J(pz),I)==b*(1-w)*a and ev(J(pz),z)==hz*(z-w)*a
    Q1=T(pz)-con(3*ht)+(x-con(w)).mul_ground(a)
    k=((x-con(w))*pz).rem(hull)
    assert k.degree()==4 and k==(x-con(w))*p+M.mul_ground(eps*(z-w))
    s=ft([u,I,w],[ev(J(k),u)/hu,ev(J(k),I)/b,O])
    assert ev(J(k),z)==hz*ev(s,z)
    Q2=T(k)-con(3*ht*(1-w))+s
    ar=(x-con(z))*Mb
    Ar=ev(ar,r); assert Ar
    sv=ft([u,I,w],[ev(J(ar),u)/hu,ev(J(ar),I)/b,O])
    assert ev(J(ar),z)==hz*ev(sv,z)
    Qv=T(ar)+sv
    assert (Q1.degree(),Q2.degree(),Qv.degree())==(1,2,1)
    if report:
        print("Identified simple cubic real root; exactly separated w,z and nonzero fresh h, excess e, and K(w).")
        print("Actual scalar helper/fresh hulls, affine first, invariant second and independent raw r-column gates all hold in the cubic field.")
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
        print("Seven actual reverse rows with signed equal trap weights -2,-2; fresh proper precedes genuine zero helper.")
        print("All 42 original D0..D5, 21 original marked inputs and the literal transported r column at each settled receiver rechecked.")
        print("The unresolved first r discrepancies, its future return, signed scalar attachment and full order are outside the claim.")
    return SimpleNamespace(**locals())

if __name__=="__main__":
    fixture(True)
