#!/usr/bin/env python3
"""Seven true raw rows: the opposite-g trap return precedes the helper."""
from fractions import Fraction
from math import prod
from types import SimpleNamespace
from sympy import CRootOf, Poly, QQ, Rational as R, oo, symbols
Y=symbols("Y")
Q=Poly(1430400*Y**4+16362285*Y**3-58538394*Y**2+51287473*Y-13564404,Y,domain=QQ)
B=(R("1.81393"),R("1.81395"))
assert Q.is_irreducible and Q.count_roots(*B)==1 and Q.eval(B[0])*Q.eval(B[1])<0
i=Q.count_roots(-oo,B[0]); assert i==1
E=QQ.algebraic_field(CRootOf(Q.as_expr(),i))
x=Poly(Y,Y,domain=E)
B=Q.refine_root(*B,eps=R(1,10**32))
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
    v=E.unit
    assert not ev(Q.set_domain(E),v) and ev(Q.diff().set_domain(E),v)
    ell=3*(r-1)*(r-2)
    hr=r**3/(36*(r-1))
    hu=-u**3*(2*r-u)/(36*(r-1)*(r-2*u))
    Mb=x*(x-1)*(x-con(u))
    M=Mb*(x-con(r))
    K0=-ev(J(M),u)/hu
    assert K0
    gamma=-ev(J(M),I)/K0
    p0=lambda h:ft([O,r,u,I],[O,hr,hu,h])
    f=lambda h:gamma*ev(J(p0(h)),u)-hu*ev(J(p0(h)),I)
    d=f(I)-f(O)
    assert d
    b=-f(O)/d
    assert b==n("4/39") and gamma-b
    w=(gamma*u-b)/(gamma-b)
    assert w==n("239/109")
    assert len(set([O,I,r,u,w,v]))==6
    ht=2*b
    p=p0(b)
    K=(x-con(w)).mul_ground(K0/(u-w))
    L=ft([u,I,w],[-ev(J(x*M),u)/hu,-ev(J(x*M),I)/b,O])
    P=K+con(ell*(1+r+u))
    C=L+P.mul_ground(1+r+u)-con(ell*(r+u+r*u))
    T=lambda f:con(ell*cf(f,3))+P.mul_ground(cf(f,4))+C.mul_ground(cf(f,5))
    E0=lambda f:6*((ev(f,O)+ev(f,I))/2-ev(J(f),I))
    assert T(M)==K and T(x*M)==L and not ev(K,w) and not ev(L,w)
    assert not (ev(J(M),I)+b*ev(K,I))
    assert not (ev(J(x*M),I)+b*ev(L,I))
    a=ev(J(p),u)/(hu*(u-w))
    assert ev(J(p),I)==b*(1-w)*a
    Q1=T(p)-con(3*ht)+(x-con(w)).mul_ground(a)
    k=(x-con(w))*p
    Th=ft([u,I],[ev(J(k),t)/(h*(t-w)) for t,h in [(u,hu),(I,b)]])
    Q2=T(k)-con(3*ht*(1-w))+(x-con(w))*Th
    assert Q1.degree()==1 and Q2.degree()==2
    D=L-x*K
    N=x*J(M)-J(x*M)
    F=D**2*M*J(k)+(N-D*p)*(x-con(w))*(D*J(M)+N*K)-N*D*M*(x-con(w))*Th
    base=x**4*(x-con(u))**2*(x-1)**2*(x-con(w))**2*Q.set_domain(E)
    assert F.degree()==14 and F==base.mul_ground(cf(F,14)/cf(base,14))
    assert ev(D,v) and ev(M,v)
    hv=ev(N,v)/ev(D,v)
    bd(hv,"-18.5","-18.4")
    pv=p+M.mul_ground((hv-ev(p,v))/ev(M,v))
    assert ev(pv,v)==hv
    if report:
        print("Exact live opposite-g trap return and distinct zero helper from the linear affine-mark ingress.")
        print("Separated simple real quartic fourth proper after the helper; both exact scalar divisions live.")

    yy=[O,I,r,u,I,v]
    h=[O,O,hr,hu,ht,hv]
    g=[O,I/6,O,O,-I/6,O]
    power=lambda j:[y**j for y in yy]
    targets=lambda y,g0,h0,f:ev(J(f),y)+g0*E0(f)+h0*ev(T(f),y)
    def active(i,degs,g0=False):
        A=[power(j)[:i] for j in degs]
        t=[targets(yy[i-1],g[i-1],h[i-1],x**j) for j in degs]
        if g0:
            A.append(g[:i]); t.append(h[i-1]+g[i-1]/2)
        return lin(A,t)
    A=[[O],[I/2,I/2],active(3,range(3)),active(4,range(4)),
       active(5,range(4),True),active(6,range(5),True)]
    assert [len(a)for a in A]==list(range(1,7)) and A[4][-1] and A[5][-1]
    ar=lin([power(j)[:5] for j in range(4)]+[g[:5]],[O,O,O,ell,I])
    assert [dot(ar,power(j)) for j in range(6)]==[ev(T(x**j),w) for j in range(6)]
    assert dot(ar,g)==I
    # Unit b is not needed: the first trap and its return have
    # the same actual live negative weight in the sample.
    b0=[n(j) for j in [1,-2,3,-4,-2,0,5]]
    YR=[*yy[:5],w,v]
    G=[bi*gi for bi,gi in zip(b0,[*g[:5],O,g[-1]])]
    H=[bi*hi for bi,hi in zip(b0[:5],h[:5])]+[I,b0[-1]*hv]
    e=I/4
    ai=[0,1,2,3,4,6]
    M0=[[O]*7 for _ in range(7)]
    for i,a0 in enumerate(A):
        for j,c in enumerate(a0):
            M0[ai[i]][ai[j]]=e*b0[ai[i]]*c/b0[ai[j]]
    for j,c in enumerate(ar):
        M0[5][j]=e*c/b0[j]
    act=lambda q:[dot(a,q)/e for a in M0]
    F0=act(H)
    M0[6][5]=e*(H[6]*ev(Q1,v)-F0[6])
    assert M0[6][5] and all(not M0[i][j]for i in range(7)for j in range(i+1,7))
    assert [a-g0/2 for a,g0 in zip(act(G),G)]==H
    assert not b0[5] and b0[1]==b0[4]==n(-2)
    assert not G[1]+G[4] and H[1]+H[4]==b0[4]*ht
    assert all(e*y not in (I,n("2/3")) for y in YR)
    dv=[]
    for j in range(6):
        Vx=[b*(e*y)**j for b,y in zip(b0,YR)]
        dj=[dot(a,Vx)-b*(e*y)**(j+1)/(j+1)for a,b,y in zip(M0,b0,YR)]
        target=[e**(j+1)*(g0*E0(x**j)+h0*ev(T(x**j),y)) for g0,h0,y in zip(G,H,YR)]
        dif=[p-q for p,q in zip(dj,target)]
        if j<=3:
            assert not any(dif)
        else:
            assert all(not dif[i]for i in [0,1,3,4,5,6])
            aa=-(ev(J(M),r)+hr*ev(K,r))
            ab=-(ev(J(x*M),r)+hr*ev(L,r))
            val=aa if j==4 else ab+(1+r+u)*aa
            assert dif[2]==e**(j+1)*b0[2]*val and dif[2]
        assert dj[1]+dj[4]==e**(j+1)*H[4]*ev(T(x**j),I)
        dv.append(dj)
    tilted=[act([h*(y-w)**j for y,h in zip(YR,H)])for j in range(3)]
    for j,Q0 in enumerate([Q1,Q2]):
        assert tilted[j][1]+tilted[j][4]==H[4]*ev(Q0,I)
        assert all(tilted[j][i]==H[i]*ev(Q0,YR[i])for i in [0,3,5,6])
    # Independent uncontracted original inputs, and polynomial checks
    # at the exceptional zero and at the new fourth proper.
    hull=M*(x-con(v))
    for j in range(3):
        f=(x-con(w))**j*p
        assert tilted[j][5]==ev(T(f),w)-3*ht*(1-w)**j
        f=((x-con(w))**j*pv).rem(hull)
        assert tilted[j][6]==b0[6]*(ev(J(f),v)+hv*(ev(T(f),v)-3*ht*(1-w)**j))+(M0[6][5]/e if j==0 else O)
    for i,A0 in enumerate(M0):
        for j,b in enumerate([tilted[0][i],tilted[1][i]+w*tilted[0][i],
                    tilted[2][i]+2*w*tilted[1][i]+w*w*tilted[0][i]]):
            assert dot(A0,[h*y**j for h,y in zip(H,YR)])==e*b
    if report:
        print("Seven physical reverse rows, one genuine zero and an actual live split trap pair with weights -2,-2.")
        print("All 42 original raw D0..D5 values checked; actual signed trap pools and both raw pooled marks paid.")
        print("All 21 original h,Yh,Y^2h actions replayed; live helper-to-fourth tap.")
        print("The distinct r return, W8 tap gate, scalar quadrature and full order are not asserted.")
    return SimpleNamespace(**locals())

if __name__=="__main__":
    fixture(True)
