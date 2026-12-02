#!/usr/bin/env python3
"""Literal projected ninth test on every available cubic filler of the new root."""
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path
import sys
from flint import arb as B,arb_poly as P,arb_mat as Mat

R=Path(__file__).resolve().parents[1]
d=R/"dirk14-null-restore-fifth-delay-moving-scalar"
m=d/"SHA256SUMS"
assert sha256(m.read_bytes()).hexdigest()=="a466cbc8d24f4159d506ccc635ef81df2b3f0c864c5d77a515940c9b7ad05e79"
for l in m.read_text().splitlines():
    h,f=l.split(maxsplit=1)
    assert sha256((d/f).read_bytes()).hexdigest()==h
sys.path.insert(0,str(d))
sp=spec_from_file_location("actual_new_join",d/"replay.py")
old=module_from_spec(sp);sp.loader.exec_module(old)
Z,I=B(0),B(1)
X=P([Z,I]);hull=P.from_roots
dot=lambda a,b:sum((x*y for x,y in zip(a,b)),Z)
J=lambda p:p.integral()
def nz(x):
    assert 0 not in x,x
    return x
def solve(u,v):
    M=Mat(u)
    nz(M.det())
    return list(M.solve(Mat([[x]for x in v])))
def fit(u,v):
    return P(solve([[x**j for j in range(len(u))]for x in u],v))
def flag():
    C,fill,allx,b=old.proof()
    H=C.head
    Y,G,hh=[list(t.v for t in v)for v in (H.Y,H.G,H.H)]
    R0=[[t.v for t in v]for v in H.A]
    u=[row for row in R0 if len(row)>0]
    assert [len(r)for r in u]==list(range(1,9))
    x=[y*C.eta.v for y in Y]
    p=[7,2,3,4,5,6]
    X0=[x[j]for j in p]
    assert all(0 in v-w for v,w in zip(X0,allx[4:10]))
    F=hull(X0);L3=hull(fill)
    ax,xb=C.ax.v,C.xb.v
    so,aa=C.s.v,C.a.v
    rho=aa**5*(2*aa*aa-7*aa+7)/(7*aa*aa-7*aa+2)
    assert 0<xb<ax<1 and 0<rho<1
    phi=hull([I,ax,xb])
    def lam(q):
        k=J(phi*q)
        return (1-rho)*(k(ax)-k(I))-rho*(k(xb)-k(ax))
    den=nz(lam(L3))
    assert B("-.000128")<den<B("-.000126")
    print("Actual signed projected receiver Lambda(L3) strictly in (-.000128,-.000126).")
    r2=[lam(hull(fill[:j]+fill[j+1:]))/den for j in range(3)]
    for j in range(4):
        assert 0 in (I if j==3 else Z)+dot(r2,[t**j/nz(L3.derivative()(t))for t in fill])-lam(X**j)/den
    low=[[y**j for y in Y]for j in range(6)]+[G,hh,[y*v for y,v in zip(Y,hh)]]
    a6=[y**6 for y in Y];h2=[y*y*v for y,v in zip(Y,hh)];h3=[y**3*v for y,v in zip(Y,hh)]
    src=[[(dot(u[j],a6)-Y[j]**7/7-B("15/7")*G[j])/nz(hh[j]),
          dot(u[j],h2)/hh[j],dot(u[j],h3)/hh[j]]for j in p]
    for k in (0,1):
        assert hh[k]==Z
        assert 0 in dot(u[k],a6)-Y[k]**7/7-B("15/7")*G[k]
        assert 0 in dot(u[k],h2) and 0 in dot(u[k],h3)
    P0=[fit(X0,list(v))for v in zip(*src)]
    boxes=[
        ((".115",".117"),(".65",".66"),("1.24","1.26")),
        ((".375",".378"),("1.67","1.68"),("3.30","3.33")),
        (("-.0067","-.0065"),("-.0292","-.0289"),("-.058","-.057")),
    ]
    for j,t in enumerate(fill):
        xj=10+j
        assert 0 in t-allx[xj]
        m=J(hull(allx[:xj]+allx[xj+1:]))(I)
        hp=nz(t*C.U.v/nz(m))
        y=t/nz(C.eta.v)
        V=[y**k for k in range(6)]+[Z,hp,y*hp]
        target=[t.v for t in H.td(old.D(y),old.Z,old.D(hp))]
        inp=[list(v)+[r]for v,r in zip(low,V)]
        A9=solve(inp,target)
        assert all(0 in dot(A9,f)-g for f,g in zip(inp,target))
        act=[(dot(A9,a6+[y**6])-y**7/7)/hp,
             dot(A9,h2+[y*y*hp])/hp,dot(A9,h3+[y**3*hp])/hp]
        req=[f(t)+f[5]*F(t)*r2[j]for f in P0]
        dv=[x-y for x,y in zip(act,req)]
        assert all(B(l)<v<B(h)for v,(l,h) in zip(dv,boxes[j]))
        nz(A9[-1])
        print("Physical ninth slot",j+1,"strict original three high intervals:",boxes[j])
    # Diagnostic but genuinely conditioned forced ninth (regular branch).
    Y0=[Z,*[Y[j]for j in p]]
    p0=fit(Y0,[Z,hh[7]/2,*hh[2:7]])
    M=hull(Y0)
    n=nz(p0[6])
    m=(p0[5]-n*M[6])/n
    d=X-m
    f=P([(n*M-d*p0)[j]for j in range(6)])
    C=fit(Y0[1:],[-J(f)(t)/nz(p0(t))for t in Y0[1:]])
    assert 0 in C[4] and 0 in C[5]
    C=P([C[j]for j in range(4)])
    T,rr=divmod(f*C-d*J(f),M)
    assert all(0 in j for j in rr)
    t=-T[0]/nz(T[1])
    for a in (f[5],C[3],t,M(t),t-m,f(t)):nz(a)
    X9=t*x[7]
    assert B(".6414")<X9<B(".6416") and all(0 not in X9-u for u in fill)
    print("The mandatory regular ninth physical clock lies in (.6414,.6416), off all fillers.")
if __name__=="__main__":
    flag()
