#!/usr/bin/env python3
"""Exact binding of the fixed nonquartic seventh and its eliminated return."""
from hashlib import sha256
from pathlib import Path
from math import prod

from sympy import CRootOf, Poly, QQ, Rational as Q, cancel, expand, fraction, oo, resultant, symbols

Y,HZ,HV,w=symbols("Y hz hv w")
r,u,z,v=Q(1,2),Q(7,20),Q(33,50),Q(91,100)
hr=r**3/(36*(r-1))
hu=-u**3*(2*r-u)/(36*(r-1)*(r-2*u))
sites=(r,u,z,v)
hh=(hr,hu,HZ,HV)
F=QQ.frac_field(HZ,HV)
T=Poly(8227331143087500000000000000*HZ**4-157512256340690350000000000*HZ**3
       -4436690186909447924600000*HZ**2-25570754613561425317764*HZ
       -37390617710394931125,HZ,domain=QQ)
lo,hi=Q("-0.00228781289845"),Q("-0.00228781289844")

R=Path(__file__).resolve().parents[1]/"dirk14-wide-w9-nonquartic-actual-seventh"
M=R/"SHA256SUMS"
assert sha256(M.read_bytes()).hexdigest()=="048fb39369522a80d2a96e282967c23bd2e3aa6b1fdaa971e12ff910202c71b8"
for ln in M.read_text().splitlines():
    h,f=ln.split(maxsplit=1)
    assert sha256((R/f).read_bytes()).hexdigest()==h

def p(x):
    return Poly(x,Y,domain=F)

Z,O,X=map(p,(0,1,Y))
def fit(xs,ys):
    return sum((prod((X-v for v in xs if v!=x),start=O)*(u/prod(x-v for v in xs if v!=x))
            for x,u in zip(xs,ys)),Z)

def prim(f, gens):
    a,b=fraction(cancel(f))
    assert b!=0
    return Poly(a,*gens,domain=QQ).primitive()[1]

def head():
    p=fit((0,*sites),(0,*hh))
    m=prod((X-y for y in (0,*sites)),start=O)
    j=p.integrate()
    v0=fit(sites[:3],[j.eval(y)/h for y,h in zip(sites[:3],hh[:3])])
    w0=fit(sites,[(X*p).integrate().eval(y)/h for y,h in zip(sites,hh)])
    k=fit(sites,[-m.integrate().eval(y)/h for y,h in zip(sites,hh)])
    q0=prim(j.eval(v)-HV*v0.eval(v),(HV,HZ))
    b0=(j-p*v0).quo(m)
    b1=((X*p).integrate()-p*w0).quo(m)
    c=(m.integrate()+p*k).quo(m)
    theta=(b1*v0-b0*w0).quo(X)
    ur=(v0*m.integrate()+j*k).quo(m)
    q1=prim(theta.as_expr().subs(Y,w),(w,HV,HZ))
    q2=prim(ur.as_expr().subs(Y,w),(w,HV,HZ))
    assert [q.degree_list() for q in (q0,q1,q2)]==[(2,2),(2,4,4),(3,2,2)]
    return (p,m,v0,w0,k,b0,b1,c),q0,q1,q2

def algebra():
    E,ta,sg,dh,eo,bb,v,cv,k,l,m,L,N,S=symbols("E tau sigma d e0 B0 V C K lambda mu L N e")
    D=dh*eo
    Sub={ta:cv+k*S-(m-l*S)/D, sg:(m-l*S)/D, E:v*S-bb}
    F0=ta*S+sg*eo-E
    G=ta*E-dh*sg*eo
    ll=-bb*(k*D+l)+(dh+v)*eo*l+v*v*D
    nn=bb*(cv*D-m)+(dh+v)*eo*m+v*bb*D
    assert cancel((G-v*F0).subs(Sub, simultaneous=True)-(ll*S-nn)/D)==0
    F=((cv*D-m)*L+(k*D+l)*N)*N+(m*L-l*N)*eo*L-v*N*L*D+bb*L*L*D
    assert expand(F.subs(N,L*S)-D*L*L*F0.subs(Sub,simultaneous=True))==0

def proof():
    data,q0,q1,q2=head()
    g=Poly(resultant(q1.as_expr(),q2.as_expr(),w),HV,HZ,domain=QQ)
    rr=Poly(resultant(q0.as_expr(),g.as_expr(),HV),HZ,domain=QQ)
    assert rr.degree()==51 and T.is_irreducible and rr.rem(T).is_zero
    assert rr.sqf_part().count_roots(lo,hi)==T.count_roots(lo,hi)==1
    ix=T.count_roots(-oo,lo)
    assert ix==2
    E=QQ.algebraic_field(CRootOf(T.as_expr(),ix))
    def ev(f):
        a=E.zero
        for t in Poly(f,HZ,domain=QQ).all_coeffs():
            a=a*E.unit+E.from_sympy(t)
        return a
    def at(f,x,vv=None):
        def val(q):
            aa,bb=fraction(cancel(q))
            if vv is None:
                return ev(aa)/ev(bb)
            def pol(p):
                return sum((ev(coef)*vv**i[0]for i,coef in Poly(p,HV).terms()),E.zero)
            return pol(aa)/pol(bb)
        return Poly.from_dict({i:val(coef)for i,coef in Poly(f,x).terms()},x,domain=E)
    g0=at(q0.as_expr(),HV).gcd(at(g.as_expr(),HV)).monic()
    assert g0.degree()==1
    hv=-g0.rep.TC()
    g1=at(q1.as_expr(),w,hv).gcd(at(q2.as_expr(),w,hv)).monic()
    assert g1.degree()==1
    ww=-g1.rep.TC()
    p,m,V,W,K,B0,B1,C=[at(q.as_expr(),Y,hv) for q in data]
    x=Poly(Y,Y,domain=E)
    dd=x-Poly.from_dict({(0,):ww},Y,domain=E)
    def pv(q,y=ww):
        a=E.zero
        for t in q.rep.to_list():
            a=a*y+t
        return a
    assert p.degree()==4 and V.degree()==2 and m.degree()==5
    assert ww and pv(m) and pv(V)
    e0=pv(B0)/pv(V)
    assert e0 and pv(p)+e0*pv(m)
    assert not (pv(B1)-e0*pv(W)) and not(pv(C)+e0*pv(K))
    assert p.integrate()-p*V==m*B0
    assert (x*p).integrate()-p*W==m*B1
    assert m.integrate()+p*K==m*C
    print("Original fixed nonquartic seventh pinned by the unique bracketed quartic embedding and the two exact linear specialization gcds.")
    D=dd.mul_ground(e0)
    la=W-x*V
    mu=B1-x*B0
    N=B0*(C*D-mu)+(dd+V).mul_ground(e0)*mu+V*B0*D
    L=-B0*(K*D+la)+(dd+V).mul_ground(e0)*la+V*V*D
    f=((C*D-mu)*L+(K*D+la)*N)*N+(mu*L-la*N).mul_ground(e0)*L-V*N*L*D+B0*L*L*D
    assert f.degree()==8 and f==(x**2*dd**6).mul_ground(f.rep.LC())
    print("True divided return numerator is a live multiple of Y^2(Y-w)^6 in that exact field; no separated return, including a zero affine pivot.")

if __name__=="__main__":
    algebra()
    proof()
