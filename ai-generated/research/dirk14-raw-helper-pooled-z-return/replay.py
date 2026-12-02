#!/usr/bin/env python3
"""Two genuine, individually unequal pooled scalar repairs at a physical z return."""
from fractions import Fraction
from math import prod
from types import SimpleNamespace
from sympy import Poly, QQ, Rational as R, CRootOf, oo, symbols

Y=symbols("Y")
Q=Poly(128190960*Y**4-326088326*Y**3+298970413*Y**2-102076882*Y+11263205,Y,domain=QQ)
B=(R(".33822"),R(".33823"))
assert Q.is_irreducible and Q.count_roots(*B)==1 and Q.eval(B[0])*Q.eval(B[1])<0
i=Q.count_roots(-oo,B[0]); assert i==1
E=QQ.algebraic_field(CRootOf(Q.as_expr(),i))
x=Poly(Y,Y,domain=E)
I,O=E.one,E.zero
n=lambda a:E.from_sympy(R(a))
con=lambda l:Poly.from_dict({(0,):l},Y,domain=E)
def ev(f,t):
    a=O
    for c in f.rep.to_list():
        a=a*t+c
    return a
def fit(xs,ys):
    assert len(xs)==len(set(xs))==len(ys)
    return sum((prod(((x-con(v)).mul_ground(I/(u-v)) for v in xs if u!=v),start=con(I)).mul_ground(a)
                for u,a in zip(xs,ys)),con(O))
def J(f): return f.integrate()
def cf(f,j): return f.rep.nth(j)
def dot(a,b): return sum((u*v for u,v in zip(a,b)),O)
def powv(y,j): return [t**j for t in y]

# A narrower rational interval makes even large quotient representatives
# use cheap exact outward Horner checks.
B=Q.refine_root(*B,eps=R(1,10**38))
def bound(a,l,h):
    lo=hi=Fraction(0)
    u,v=map(lambda t:Fraction(str(t)),B)
    for c in a.to_list():
        k=Fraction(str(c))
        vals=[lo*u,lo*v,hi*u,hi*v]
        lo,hi=min(vals)+k,max(vals)+k
    assert Fraction(l)<lo<=hi<Fraction(h), (l,float(lo),float(hi),h)

def lin(A,b):
    assert len(A)==len(b) and all(len(r)==len(b) for r in A)
    M=[[*r,t] for r,t in zip(A,b)]
    for j in range(len(M)):
        i=next(i for i in range(j,len(M)) if M[i][j])
        M[j],M[i]=M[i],M[j]
        h=M[j][j]; M[j]=[a/h for a in M[j]]
        for i in range(len(M)):
            if i!=j:
                h=M[i][j]; M[i]=[a-h*b for a,b in zip(M[i],M[j])]
    r=[a[-1] for a in M]
    assert all(dot(t,r)==j for t,j in zip(A,b))
    return r

def fixture(report=False):
    r,u,z=n("1/2"),n("1/5"),n("3/20")
    v=E.unit
    assert not ev(Q.set_domain(E),v) and ev(Q.diff().set_domain(E),v)
    e=I/2
    ell=3*(r-1)*(r-2)
    hr=r**3/(36*(r-I))
    hu=-u**3*(2*r-u)/(36*(r-I)*(r-2*u))
    M3=x*(x-con(r))*(x-con(u))
    M4=M3*(x-con(z))
    P=fit([r,u],[6*(I-r**3)+3*r**5/(10*hr),
                   (r+u)*ell+6*ev(M3,I)-ev(J(x*M3),u)/hu])
    K=P-con((r+u+z)*ell+6*ev(M4,I))
    assert K.degree()==1
    w=-cf(K,0)/cf(K,1)
    assert w==n("13/54") and not ev(K,w)
    L=fit([r,u,w],[-ev(J(x*M4),r)/hr,-ev(J(x*M4),u)/hu,O])
    C=L+P.mul_ground(r+u+z)-con((r*u+r*z+u*z)*ell-6*ev(M4,I))
    Lv=lambda f: P.mul_ground(cf(f,4))+C.mul_ground(cf(f,5))+con(ell*cf(f,3)-6*ev(f,I))
    T=lambda f:Lv(f)+con(6*ev(f,I))
    E0=lambda f:6*((ev(f,O)+ev(f,I))/2-ev(J(f),I))
    assert P.degree()==1 and C.degree()==2 and Lv(M4)==K and Lv(x*M4)==L
    assert not ev(L,w)
    def mk_p(h): return fit([O,r,u,z],[O,hr,hu,h])
    def diff(p): return ev(J(p),r)/(hr*(r-w))-ev(J(p),u)/(hu*(u-w))
    p0=mk_p(O); den=diff(mk_p(I))-diff(p0)
    assert den
    hz=-diff(p0)/den
    assert hz==n("1301/864000")
    p=mk_p(hz)
    assert not diff(p)
    Q1=Lv(p)+(x-con(w)).mul_ground(ev(J(p),r)/(hr*(r-w)))
    k=(x-con(w))*p
    Theta=fit([r,u],[ev(J(k),r)/(hr*(r-w)),ev(J(k),u)/(hu*(u-w))])
    Q2=Lv(k)+(x-con(w))*Theta
    assert Q1.degree()==1 and Q2.degree()==2
    assert ev(J(p),z)+hz*ev(Lv(p)-Q1,z)
    delta4z=-ev(J(M4),z)/hz-ev(K,z)
    delta5z=-ev(J(x*M4),z)/hz-ev(L,z)
    assert delta4z==n("19677/10408000")
    assert delta5z==n("204387/183180800")

    D=L-x*K
    N=x*J(M4)-J(x*M4)
    NE=N-D*p
    F=D**2*M4*J(k)+NE*(x-con(w))*(D*J(M4)+N*K)-N*D*M4*(x-con(w))*Theta
    base=x**4*(x-con(r))**2*(x-con(u))**2*(x-con(w))**2*Q.set_domain(E)
    assert F.degree()==14 and F==base.mul_ground(cf(F,14)/cf(base,14))
    # All guarded divisions are taken at the separated real root.
    assert ev(D,v) and ev(M4,v)
    hv=ev(N,v)/ev(D,v)
    pv=p+M4.mul_ground((hv-ev(p,v))/ev(M4,v))
    assert ev(pv,v)==hv
    beta_den=ev(L-K.mul_ground(v),z)
    assert beta_den
    beta=(v*ev(J(M4),z)-ev(J(x*M4),z))/beta_den
    hz2=2*beta-hz
    bound(hv,"-.00407","-.00406")
    bound(beta,".00138",".00140")
    bound(hz2,".00126",".00128")
    bound(hz2-hz,"-.00025","-.00023")
    assert len(set([O,I,r,u,z,w,v]))==7
    assert all(t!=n("2/3") and t!=I for t in [e*y for y in [O,I,r,u,z,w,v]])
    if report:
        print("Separated irreducible real quartic fourth contact; live simple root and all field pivots.")
        print("First z has two genuine individual D4,D5 deviations; the second z has a different live actual height.")

    ys=[O,I,r,u,z,v,z]
    hs=[O,O,hr,hu,hz,hv,hz2]
    gs=[O,I/6,O,O,O,O,O]
    mark1=[(t-w)*h for t,h in zip(ys,hs)]
    oldtargets=lambda y,g,h,j:y**(j+1)/(j+1)+g*E0(x**j)+h*ev(T(x**j),y)
    def active(i,jj,g=False):
        b=[oldtargets(ys[i-1],gs[i-1],hs[i-1],j) for j in jj]
        W=[powv(ys,j)[:i] for j in jj]
        if g:
            W.append(gs[:i]); b.append(hs[i-1]+gs[i-1]/2)
        return lin(W,b)
    A=[[O],[I/2,I/2],active(3,range(3)),active(4,range(4)),active(5,range(4),True),active(6,range(5),True)]
    o1=dot(A[4],mark1)
    C0=[powv(ys,j) for j in range(5)]+[gs,mark1]
    b0=[oldtargets(z,O,hz2,j) for j in range(4)]
    b0.extend([2*oldtargets(z,O,beta,4)-dot(A[4],powv(ys,4)),hz2,2*beta*ev(Q2,z)-o1])
    A.append(lin(C0,b0))
    assert [len(a) for a in A]==list(range(1,8))
    assert sum(A[6],O)==z and A[6][6]
    ah=lin([powv(ys,j)[:5] for j in range(4)]+[gs[:5]],[O,O,O,ell,I])
    assert [dot(ah,powv(ys,j)) for j in range(6)]==[ev(T(x**j),w) for j in range(6)]
    raw=[[O]*8 for _ in range(8)]
    ai=[0,1,2,3,4,6,7]
    for i,a in enumerate(A):
        for j,c in enumerate(a):
            raw[ai[i]][ai[j]]=e*c
    raw[5][:5]=[e*a for a in ah]
    H=[*hs[:5],I,hv,hz2]
    G=[*gs[:5],O,O,O]
    YR=[*ys[:5],w,v,z]
    W=[I]*5+[O,I,I]
    def act(t):return [dot(a,t)/e for a in raw]
    out0=act(H)
    raw[6][5]=e*(hv*ev(Q1,v)-out0[6])
    raw[7][5]=e*(2*beta*ev(Q1,z)-out0[4]-out0[7])
    assert raw[6][5] and raw[7][5]
    bound(raw[6][5],"-.0001976","-.0001975")
    bound(raw[7][5],".0000974",".0000976")
    bound(raw[7][7],"-.2254","-.2253")
    bound(beta_den,"-.00605","-.00604")
    assert all(not raw[i][j] for i in range(8) for j in range(i+1,8))
    assert [a-b/2 for a,b in zip(act(G),G)]==H
    assert not W[5] and all(W[k] for k in [0,1,2,3,4,6,7]) and W[4]+W[7]==n(2)
    Ds=[]
    for j in range(6):
        f=x**j
        Dact=[dot(a,[b*(e*y)**j for b,y in zip(W,YR)])-b*(e*y)**(j+1)/(j+1)
              for a,b,y in zip(raw,W,YR)]
        desired=[e**(j+1)*(g*E0(f)+h*ev(T(f),y)) for g,h,y in zip(G,H,YR)]
        off=[a-b for a,b in zip(Dact,desired)]
        if j<=3:
            assert not any(off)
        else:
            assert all(not off[i] for i in [0,1,2,3,5,6])
            expected=delta4z if j==4 else delta5z+(r+u+z)*delta4z
            assert off[4]==e**(j+1)*hz*expected and off[4] and off[7]==-off[4]
        Ds.append(Dact)
    shifted=[act([(y-w)**j*h for y,h in zip(YR,H)]) for j in range(3)]
    for j,M in enumerate([Q1,Q2]):
        z0=shifted[j]
        assert all(z0[i]==H[i]*ev(M,YR[i]) for i in [0,1,2,3,5,6])
        assert z0[4]+z0[7]==2*beta*ev(M,z)
    assert shifted[0][4]!=H[4]*ev(Q1,z)
    # The third true mark is audited, not prescribed as a global cubic.
    a3=fit(ys[:6],[(y-w)*(y-z)*h for y,h in zip(ys[:6],hs[:6])])
    assert not ev(a3,z)
    desired3=(z-w)*2*beta*ev(Q2,z)+2*ev(J(a3),z)+2*beta*ev(T(a3),z)
    assert shifted[2][4]+shifted[2][7]==desired3
    for i,row in enumerate(raw):
        for j,rj in enumerate([shifted[0][i],shifted[1][i]+w*shifted[0][i],
                               shifted[2][i]+2*w*shifted[1][i]+w*w*shifted[0][i]]):
            assert dot(row,[h*y**j for h,y in zip(H,YR)])==e*rj
    if report:
        print("Eight literal lower-triangular raw positions, including real zero helper and both live unequal z rows.")
        print("All 48 original raw D0..D5 entries checked, with the two exact nonzero z discrepancies canceled only on pooling.")
        print("All 24 original marked inputs replayed; two pooled marks repaired, both outgoing helper taps and z-return self live.")
        print("This is a local raw prefix, not a signed scalar attachment or an ordinary order-fourteen tableau.")
    return SimpleNamespace(**locals())

if __name__=="__main__":
    fixture(True)
