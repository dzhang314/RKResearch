#!/usr/bin/env python3
"""Literal grade-nine-flat first r and genuinely later raw r-tap."""
from fractions import Fraction
from math import prod
from types import SimpleNamespace
from sympy import CRootOf, Poly, QQ, Rational as R, oo, symbols
Y,B0=symbols("Y B0")
Q=Poly(3726*B0**5-29673*B0**4+100116*B0**3-172890*B0**2+152950*B0-55125,B0,domain=QQ)
B=(R("1.15429"),R("1.15430"))
assert Q.is_irreducible and Q.count_roots(*B)==1 and Q.eval(B[0])*Q.eval(B[1])<0
i=Q.count_roots(-oo,B[0]); assert i==0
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
    r,u=n("1/2"),n("1/6")
    e=E.unit
    assert not ev(Q.set_domain(E),e) and ev(Q.diff().set_domain(E),e)
    hr=r**3/(36*(r-1))
    hu=-u**3*(2*r-u)/(36*(r-1)*(r-2*u))
    la=3*(r-1)*(r-2)
    M3=x*(x-con(r))*(x-con(u))
    M=M3*(x-1)
    P=ft([r,u],[6*(1-r**3)+3*r**5/(10*hr),
                (r+u)*la+6*ev(M3,I)-ev(J(x*M3),u)/hu])
    K=P-con(la*(1+r+u))
    assert ev(K,I)
    b=-ev(J(M),I)/ev(K,I)
    assert b==n("5/18"); ht=2*b
    p=ft([O,r,u,I],[O,hr,hu,b])
    V=ft([r,u],[ev(J(p),r)/hr,ev(J(p),u)/hu])
    assert ev(J(p),I)==b*ev(V,I)
    pz=p+M.mul_ground(e)
    S=V-K.mul_ground(e)
    F=(J(pz)-S*pz).exquo(M)
    assert F.degree()==1
    z=-cf(F,0)/cf(F,1)
    assert z==(e-1)*(27*e-35)/(8*e*(3*e-5))
    assert cf(S,1)
    w=-cf(S,0)/cf(S,1)
    assert len(set([O,I,r,u,z,w]))==6
    bd(z,".04167",".04169");bd(w,"-.49775","-.49773")
    hz=ev(pz,z);bd(hz,"-.00012486","-.00012485")
    hull=(x-con(z))*M
    pts=[u,I,z]; heights=[hu,b,hz]
    B1=ft(pts,[ev(J(hull),t)/h for t,h in zip(pts,heights)])
    B2=ft(pts,[ev(J(J(pz)),t)/h for t,h in zip(pts,heights)])
    assert not ev(B1,w) and not ev(B2,w) and not ev(S,w)
    L=-B1+K.mul_ground(z)
    C=L+P.mul_ground(1+r+u)-con(la*(r+u+r*u))
    T=lambda f:con(la*cf(f,3))+P.mul_ground(cf(f,4))+C.mul_ground(cf(f,5))
    E0=lambda f:6*((ev(f,O)+ev(f,I))/2-ev(J(f),I))
    assert T(M)==K and T(hull)==-B1
    k=((x-con(w))*pz).rem(hull)
    assert k==(x-con(w))*pz-hull.mul_ground(e)
    Q1=T(pz)-con(3*ht)+S
    Q2=T(k)-con(3*ht*(1-w))+(x-con(w))*S-B2-B1.mul_ground(e)
    assert Q1.degree()==1 and Q2.degree()==2
    if report: print("Exact separated quintic branch; original scalar and invariant helper quadratics agree, literal helper self earned zero.")
    yy=[O,I,r,u,I,z]
    h=[O,O,hr,hu,ht,hz]
    g=[O,I/6,O,O,-I/6,O]
    powv=lambda j:[y**j for y in yy]
    tar=lambda t,g0,h0,f:ev(J(f),t)+g0*E0(f)+h0*ev(T(f),t)
    def active(i,jj,marked=False):
        A=[powv(j)[:i] for j in jj]
        b0=[tar(yy[i-1],g[i-1],h[i-1],x**j)for j in jj]
        if marked:
            A.append(g[:i])
            b0.append(h[i-1]+g[i-1]/2)
        a=lin(A,b0)
        assert all(dot(a,ff)==v for ff,v in zip(A,b0))
        return a
    A=[[O],[I/2,I/2],active(3,range(3)),active(4,range(4)),
       active(5,range(4),True),active(6,range(5),True)]
    assert not A[4][-1] and A[5][-1]
    ar=lin([powv(j)for j in range(5)]+[g],[O,O,O,la,ev(P,w),I])
    assert [dot(ar,powv(j))for j in range(6)]==[ev(T(x**j),w)for j in range(6)]
    assert dot(ar,g)==I
    b0=[n(i)for i in [1,-2,3,-4,-2,5,0]]
    eta=I/4
    raw=[[O]*7 for _ in range(7)]
    for i,a in enumerate(A):
        for j,v in enumerate(a):raw[i][j]=eta*b0[i]*v/b0[j]
    for j,v in enumerate(ar):raw[6][j]=eta*v/b0[j]
    raw[6][6]=eta*ev(S,w)
    assert not raw[6][6] and raw[6][2] and raw[6][5]
    assert all(not raw[i][j] for i in range(7) for j in range(i+1,7))
    H=[*(b*h for b,h in zip(b0,h)),I]
    G=[*(b*g for b,g in zip(b0,g)),O]
    YR=[*yy,w]
    act=lambda v:[dot(a,v)/eta for a in raw]
    assert [v-g/2 for v,g in zip(act(G),G)]==H
    assert b0[1]==b0[4]==n(-2) and not G[1]+G[4] and H[1]+H[4]==b0[4]*ht
    assert not b0[6] and all(b0[i]for i in range(6))
    assert all(eta*t not in [I,n("2/3"),n("1/3")] for t in YR)
    for j in range(6):
        D0=[dot(a,[b*(eta*t)**j for b,t in zip(b0,YR)])-b*(eta*t)**(j+1)/(j+1)
            for a,b,t in zip(raw,b0,YR)]
        diff=[v-eta**(j+1)*(gg*E0(x**j)+hh*ev(T(x**j),t))
              for v,gg,hh,t in zip(D0,G,H,YR)]
        if j<5: assert not any(diff)
        else:
            assert diff[2] and all(not diff[i]for i in [0,1,3,4,5,6])
            assert diff[2]==-eta**6*b0[2]*(ev(J(hull),r)+hr*ev(T(hull),r))
        assert D0[1]+D0[4]==eta**(j+1)*H[4]*ev(T(x**j),I)
    marked=[act([(t-w)**j*h for t,h in zip(YR,H)])for j in range(3)]
    assert marked[0]==[h*ev(Q1,t)for t,h in zip(YR,H)]
    err=[v-h*ev(Q2,t)for v,h,t in zip(marked[1],H,YR)]
    assert err[2] and all(not err[i]for i in [0,1,3,4,5,6])
    for i,row in enumerate(raw):
        for j,a in enumerate([marked[0][i],marked[1][i]+w*marked[0][i],
                      marked[2][i]+2*w*marked[1][i]+w*w*marked[0][i]]):
            assert dot(row,[t**j*h for t,h in zip(YR,H)])==eta*a
    # Test the actual would-be vertical output on physical r alone,
    # since the promised second r is still genuinely future.
    f=x*(x-1)*(x-con(u))*(x-con(z))
    c=ev(f,r)*b0[2]/eta
    Vy=[c*a[2] for a in raw]
    Vh=[Vy[3]/H[3],(Vy[1]+Vy[4])/(H[1]+H[4]),Vy[5]/H[5],Vy[6]/H[6]]
    VV=ft([u,I,z,w],Vh)
    assert VV.degree()==3
    if report:
        print("Seven original signed rows; D0..D4 and the first raw mark are individually exact at r.")
        print("Actual first-r D5 and shifted-second discrepancies are both live; literal transported r values have strict cubic degree.")
        print("No additional weights, signed scalar attachment or physical eighth row is claimed.")
    return SimpleNamespace(**locals())

if __name__=="__main__":
    fixture(True)
