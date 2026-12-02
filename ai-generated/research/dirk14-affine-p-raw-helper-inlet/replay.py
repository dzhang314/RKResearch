#!/usr/bin/env python3
"""Exact physical zero-helper inlet and two prospective pooled-mark contacts."""
from fractions import Fraction
from math import prod
from types import SimpleNamespace
from sympy import Poly, QQ, Rational as R, CRootOf, oo, symbols

Y,U=symbols("Y U")
F=Poly(3328*U**6-13728*U**5+21012*U**4-14998*U**3+5253*U**2-858*U+52,U,domain=QQ)
ZI=Poly((53248*U**5-212160*U**4+301560*U**3-183903*U**2+46952*U-3584)/902,U,domain=QQ)
UI=(R(41275550863,10**11),R(41275550865,10**11))
assert F.count_roots(*UI)==1 and F.eval(UI[0])*F.eval(UI[1])<0
assert F.is_irreducible
j=F.count_roots(-oo,UI[0]); assert j==2
E=QQ.algebraic_field(CRootOf(F.as_expr(),j))
x=Poly(Y,Y,domain=E)
I,O=E.one,E.zero
n=lambda a:E.from_sympy(R(a))
con=lambda a:Poly.from_dict({(0,):a},Y,domain=E)
def ev(f,t):
    a=O
    for q in f.rep.to_list():
        a=a*t+q
    return a
def ft(xs,ys):
    assert len(xs)==len(set(xs))==len(ys)
    return sum((prod(((x-con(v)).mul_ground(I/(u-v)) for v in xs if u!=v),start=con(I)).mul_ground(a)
                for u,a in zip(xs,ys)),con(O))
def cf(f,j): return f.rep.nth(j)
def J(f): return f.integrate()
def dot(a,b): return sum((u*v for u,v in zip(a,b)),O)

def bound(a,l,h):
    """Outward rational Horner bound in the identified real embedding."""
    lo=hi=Fraction(0)
    u,v=map(lambda t:Fraction(str(t)),UI)
    for c in a.to_list():
        q=Fraction(str(c))
        products=[lo*u,lo*v,hi*u,hi*v]
        lo,hi=min(products)+q,max(products)+q
    assert Fraction(l)<lo<=hi<Fraction(h), (l,lo,hi,h)

def lin(A,vs):
    M=[[*r,t] for r,t in zip(A,vs)]
    assert len(M)==len(A)==len(vs) and all(len(r)==len(M)+1 for r in M)
    for k in range(len(M)):
        i=next(i for i in range(k,len(M)) if M[i][k])
        M[k],M[i]=M[i],M[k]
        d=M[k][k]
        M[k]=[a/d for a in M[k]]
        for i in range(len(M)):
            if i!=k:
                a=M[i][k]
                M[i]=[v-a*w for v,w in zip(M[i],M[k])]
    a=[r[-1] for r in M]
    assert all(dot(row,a)==b for row,b in zip(A,vs))
    return a

def fixture(report=False):
    u=E.unit
    assert not ev(F.set_domain(E),u)
    z=O
    for t in ZI.all_coeffs(): z=z*u+n(t)
    r=n(R(1,2))
    ell=3*(r-I)*(r-2)
    assert r and r-I and r-u and u and u-I and r-2*u and 2*r-u
    hr=r**3/(36*(r-I))
    hu=-u**3*(2*r-u)/(36*(r-I)*(r-2*u))
    M3=x*(x-con(r))*(x-con(u))
    M4=M3*(x-con(z))
    Pr=6*(I-r**3)+3*r**5/(10*hr)
    Pu=(r+u)*ell+6*ev(M3,I)-ev(J(x*M3),u)/hu
    P=ft([r,u],[Pr,Pu])
    K=P-con((r+u+z)*ell+6*ev(M4,I))
    assert K.degree()==1 and cf(K,1)
    w=-cf(K,0)/cf(K,1)
    assert ev(K,z)
    hz=-ev(J(M4),z)/ev(K,z)
    assert hr and hu and hz
    p=ft([O,r,u,z],[O,hr,hu,hz])
    L=ft([r,u,z],[-ev(J(x*M4),t)/h for t,h in zip([r,u,z],[hr,hu,hz])])
    C=L+P.mul_ground(r+u+z)-con((r*u+r*z+u*z)*ell-6*ev(M4,I))
    Lv=lambda f: P.mul_ground(cf(f,4))+C.mul_ground(cf(f,5))+con(ell*cf(f,3)-6*ev(f,I))
    assert C.degree()==2 and Lv(M4)==K and Lv(x*M4)==L
    assert not ev(K,w) and not ev(L,w)
    for t,a in zip([r,u,z],[hr,hu,hz]):
        assert not ev(J(M4)+K.mul_ground(a),t)
        assert not ev(J(x*M4)+L.mul_ground(a),t)

    V0=[ev(J(p),t)/h for t,h in zip([r,u,z],[hr,hu,hz])]
    QA=Lv(p)+ft([w,r],[O,V0[0]])
    assert QA.degree()==1 and ev(QA,u)==ev(Lv(p),u)+V0[1]
    assert ev(QA,z)!=ev(Lv(p),z)+V0[2]
    k=(x-con(w))*p
    Theta=ft([r,u],[ev(J(k),t)/(a*(t-w)) for t,a in zip([r,u],[hr,hu])])
    QB=Lv(k)+(x-con(w))*Theta
    assert QB.degree()==2 and cf(QB,2)==n(-3)
    D=L-x*K
    N=x*J(M4)-J(x*M4)
    G=(N-D*p).exquo(M4)
    R4=D**2*J(k)+G*(x-con(w))*(D*J(M4)+N*K)-N*D*(x-con(w))*Theta
    v=4*(r+u+z)/9
    fact=x**3*(x-con(r))*(x-con(u))*(x-con(z))*(x-con(w))**2*(x-con(v))**2
    assert R4.degree()==10 and R4==fact.mul_ground(cf(R4,10))
    assert ev(D,v) and ev(M4,v)
    hv=ev(N,v)/ev(D,v)
    pv=p+M4.mul_ground(ev(G,v)/ev(D,v))
    assert ev(pv,v)==hv and ev(L-x*K,v)*hv==ev(N,v)
    for a,l,h in [(u,".41275",".41276"),(z,".16668",".16669"),(w,".63628",".63629"),
                  (v,".47975",".47976"),(hr,"-.00695","-.00694"),(hu,"-.00706","-.00704"),
                  (hz,".00976",".00978"),(hv,"-.00670","-.00668")]:
        bound(a,l,h)
    if report:
        print("Exact sextic real embedding, live early labels/heights, and two original scalar helper contacts.")
        print("The two eventual singleton first marks and the actual helper pay the affine guard; the z output is distinct.")
        print("Exact invariant-second-mark numerator has only the guarded new double contact v=4(r+u+z)/9.")

    ys=[O,I,r,u,z,v]
    gs=[O,I/6,O,O,O,O]
    hs=[O,O,hr,hu,hz,hv]
    powers=lambda j:[y**j for y in ys]
    E0=lambda f:6*((ev(f,O)+ev(f,I))/2-ev(J(f),I))
    T=lambda f:Lv(f)+con(6*ev(f,I))
    def tar(f,t,g,h): return ev(J(f),t)+g*E0(f)+h*ev(T(f),t)
    def a(i,ds,g=False):
        A=[powers(j)[:i] for j in ds]
        if g: A.append(gs[:i])
        vs=[tar(x**j,ys[i-1],gs[i-1],hs[i-1]) for j in ds]
        if g: vs.append(hs[i-1]+gs[i-1]/2)
        return lin(A,vs)
    A=[[O],[I/2,I/2],a(3,range(3)),a(4,range(4)),a(5,range(4),True),a(6,range(5),True)]
    assert [len(row) for row in A]==list(range(1,7))
    ae=[[dot(t,powers(j)) for j in range(6)]+[dot(t,gs)] for t in A]
    for i in range(6):
        assert ae[i]==[tar(x**j,ys[i],gs[i],hs[i]) for j in range(6)]+[hs[i]+gs[i]/2]
    half=I/2
    ah=lin([powers(j)[:5] for j in range(4)]+[gs[:5]],[O,O,O,ell,I])
    assert ah[1]==n(6) and [dot(ah,powers(j)) for j in range(6)]==[cf(T(x**j),0) if j<=3 else ev(T(x**j),w) for j in range(6)]
    assert dot(ah,gs)==I
    idx=[0,1,2,3,4,6]
    py=[*ys[:5],w,v]
    bz=[I]*5+[O,I]
    pH=[*hs[:5],I,hv]
    pG=[*gs[:5],O,O]
    raw=[[O]*7 for _ in range(7)]
    for m,i in enumerate(idx):
        for j,a0 in enumerate(A[m]): raw[i][idx[j]]=half*a0
    for j,a0 in enumerate(ah): raw[5][j]=half*a0
    base=dot(raw[6],pH)/half
    raw[6][5]=half*(hv*ev(QA,v)-base)
    bound(raw[6][5],"-.0000210","-.0000209")
    assert all(not raw[i][j] for i in range(7) for j in range(i+1,7))
    assert [dot(row,pG)/half-g/2 for row,g in zip(raw,pG)]==pH
    for j in range(6):
        f=x**j
        for i,(y,b,h,g) in enumerate(zip(py,bz,pH,pG)):
            actual=dot(raw[i],[b0*(half*t)**j for b0,t in zip(bz,py)])-b*(half*y)**(j+1)/(j+1)
            assert actual==half**(j+1)*(g*E0(f)+h*ev(T(f),y))
    assert not bz[5] and not raw[5][5] and pH[5]==I

    # Validate the three original marked inputs separately against scalar
    # polynomial representatives of the existing physical h values.
    MS=M4*(x-con(v))
    out=[[] for _ in range(3)]
    for j in range(3):
        fst=(x-con(w))**j*p
        last=((x-con(w))**j*pv).rem(MS)
        target=[O,O]
        target.extend(ev(J(fst),t)+h*ev(Lv(fst),t) for t,h in zip([r,u,z],[hr,hu,hz]))
        target.append(ev(Lv(fst),w))
        target.append(ev(J(last),v)+hv*ev(Lv(last),v)+(raw[6][5]/half if j==0 else O))
        vec=[(t-w)**j*h for t,h in zip(py,pH)]
        out[j]=[dot(row,vec)/half for row in raw]
        assert out[j]==target
    for j,Pmark in enumerate([QA,QB]):
        assert all(out[j][i]==pH[i]*ev(Pmark,py[i]) for i in [0,1,2,3,5,6])
        assert (out[j][4]==pH[4]*ev(Pmark,z)) == (j==1)
    # Convert the exact changed basis back to h, Yh, Y^2h.
    for i,row in enumerate(raw):
        for j,a0 in enumerate([out[0][i],out[1][i]+w*out[0][i],out[2][i]+2*w*out[1][i]+w*w*out[0][i]]):
            assert dot(row,[h*y**j for h,y in zip(pH,py)])==half*a0
    if report:
        print("Six active P5+g rows (42 checks); seven physical raw transforms D0..D5 (42 checks); actual G-to-H on all seven.")
        print("All 21 original raw h,Yh,Y^2h outputs agree; the live nonzero helper-to-v tap pays the two projected marks at v.")
        print("No z return, other suffix rows, signed scalar rule or ordinary order-fourteen method is asserted.")
    return SimpleNamespace(**locals())

if __name__=="__main__":
    fixture(True)
