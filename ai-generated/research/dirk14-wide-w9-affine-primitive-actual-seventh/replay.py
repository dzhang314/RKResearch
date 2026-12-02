#!/usr/bin/env python3
"""Degree-three affine-primitive geometry and literal seven-row construction."""
from pathlib import Path
from hashlib import sha256
from types import SimpleNamespace
import sys

from sympy import CRootOf,Poly,QQ,Rational as Q,symbols

R=Path(__file__).resolve().parents[1]
F=R/"dirk14-wide-w9-six-and-gates"
P=F/"SHA256SUMS"
assert sha256(P.read_bytes()).hexdigest()=="9eb585d930541619eeb6d9a2bcc27d14ffc544a02be6d5eedcf83823c7358437"
for ln in P.read_text().splitlines():
    h,f=ln.split(maxsplit=1)
    assert sha256((F/f).read_bytes()).hexdigest()==h
sys.path.insert(0,str(F))
from frame import B,D,Z,I,X,fit,hull,ctx,c,J,guard,lins,powv,dp,rat

y,b=symbols("Y b")
T=Poly(1025*b**3-2380*b*b-48496*b+56448,b,domain=QQ)
ctx.dps=205

def shape():
    assert T.is_irreducible and len(T.intervals())==3
    assert T.count_roots(Q("-6.406"),Q("-6.405"))==1
    E=QQ.algebraic_field(CRootOf(T.as_expr(),0))
    beta=E.unit
    x=Poly(y,y,domain=E)
    one=E.one
    def n(a):return E.from_sympy(Q(a))
    def con(t):return Poly.from_dict({(0,):t},y,domain=E)
    def ev(p,t):
        q=E.zero
        for z in p.rep.to_list():q=q*t+z
        return q
    u=n(Q(2,5))
    hu=u**3*(2-u)/(2*u-1)
    p2=(hu/u-one-beta*(u*u-one)-(u**3-one))/(u-one)
    p=x*(x**3+x*x*con(beta)+x*con(p2)+con(-beta-p2))
    assert ev(p,one)==one and ev(p,u)==hu
    j=p.integrate()
    v1=(ev(j,u)/hu-ev(j,one))/(u-one)
    assert v1==n(Q(-71,100))
    V=x.mul_ground(v1)+con(ev(j,one)-v1)
    B0=n(Q(1,5))-v1
    assert B0==n(Q(91,100))
    M=(j-p*V).mul_ground(one/B0)
    assert M.degree()==5 and M.is_monic
    g=M.exquo(x*(x-1)*(x-con(u)))
    assert g.degree()==2 and g.is_monic
    F=M.exquo(x)
    inv=p.exquo(x).invert(F)
    r2=(x*x*p).rem(M)
    W=((x*p).integrate().exquo(x)*inv).rem(F)
    U=(r2.integrate().exquo(x)*inv).rem(F)
    K=(-M.integrate().exquo(x)*inv).rem(F)
    B1=((x*p).integrate()-p*W).exquo(M)
    B2=(r2.integrate()-p*U).exquo(M)
    C=(M.integrate()+p*K).exquo(M)
    assert M.integrate().mul_ground(B0)==(x-con(V.rep.TC()))*j-(x*p).integrate().mul_ground(v1+1)
    th1=(B1*V-W.mul_ground(B0)).exquo(x)
    th2=(B2*V-U.mul_ground(B0)).exquo(x)
    assert (th1.degree(),th2.degree())==(1,2)
    G=th1.gcd(th2).monic()
    assert G.degree()==1
    w=-G.rep.TC()
    assert w and ev(M,w) and ev(V,w) and ev(j,w)
    e0=B0/ev(V,w)
    hw=ev(j,w)/ev(V,w)
    assert hw==ev(p,w)+e0*ev(M,w)
    assert not (ev(M.integrate(),w)+hw*ev(K,w))
    iso=T.intervals(eps=Q(1,10**118))[0][0]
    assert Q("-6.406")<iso[0]<=iso[1]<Q("-6.405")
    beta_box=B(str(iso[0])).union(B(str(iso[1])))
    def cast(t):
        a=B(0)
        for z in t.to_list():a=a*beta_box+B(str(z))
        return D(a)
    B1g,Cg=cast(g.rep.nth(1)),cast(g.rep.nth(0))
    dis=(B1g*B1g-4*Cg).sqroot()
    z,v=(-B1g-dis)/2,(-B1g+dis)/2
    assert B("2.1916")<z.v<B("2.1918") and B("3.8732")<v.v<B("3.8734")
    hh=[cast(ev(p,one)),cast(ev(p,u))]
    def poly(f,t):
        o=Z
        for z in f.rep.to_list():o=o*t+cast(z)
        return o
    hh.extend([poly(p,z),poly(p,v),cast(hw)])
    ys=[I,cast(u),z,v,cast(w)]
    assert B("6.3026")<ys[-1].v<B("6.3027")
    assert B("-.2376")<cast(e0).v<B("-.2374")
    print("Affine adjusted V has exact slope -71/100, B0=91/100, two real hull roots and one common live separated fifth clock in a real cubic field.")
    return SimpleNamespace(E=E,p=p,M=M,V=V,W=W,K=K,C=C,B0=B0,B1=B1,B2=B2,U=U,
                           r2=r2,w=w,e0=e0,hw=hw,cast=cast,ys=ys,hh=hh)

def physical(H,orientation):
    ys=list(H.ys)
    hh=list(H.hh)
    if orientation==-1:
        ys[2],ys[3]=ys[3],ys[2]
        hh[2],hh[3]=hh[3],hh[2]
    alpha=rat(1,2)
    Y=[Z,I,*[alpha*t for t in ys]]
    r,u,z,v,w=Y[2:]
    gamma=r**3/(36*(r-I))/hh[0]
    hh=[Z,Z,*[gamma*t for t in hh]]
    hr,hu,hz,hv,hw=hh[2:]
    assert 0 in (hu+u**3*(2*r-u)/(36*(r-I)*(r-2*u))).v
    g=[Z,rat(1,6),Z,Z,Z,Z,Z]
    ell=3*(r-I)*(r-2)
    sq=lambda x,n,more:lins([powv(Y[:x],j)for j in range(n)]+([g[:x]]if len(more)>n else []),more)
    A=[[Z],[rat(1,2),rat(1,2)],
       sq(3,3,[r,r*r/2,r**3/3]),sq(4,4,[u,u*u/2,u**3/3,u**4/4+ell*hu]),
       sq(5,4,[z,z*z/2,z**3/3,z**4/4+ell*hz,hz])]
    P4=fit(Y[2:5],[(dp(A[j],powv(Y,4))-Y[j]**5/5)/hh[j]for j in range(2,5)])
    Q0=fit(Y[2:5],[dp(A[j],hh)/hh[j]for j in range(2,5)])
    A.append(sq(6,5,[v,v*v/2,v**3/3,v**4/4+ell*hv,v**5/5+hv*P4(v),hv]))
    C=fit(Y[2:6],[(dp(A[j],powv(Y,5))-Y[j]**6/6)/hh[j]for j in range(2,6)])
    R,S=[fit(Y[2:6],[dp(A[j],[x**k*h for x,h in zip(Y,hh)])/hh[j]for j in range(2,6)])for k in (1,2)]
    def T(f):
        return ell*f[3]+P4*f[4]+C*f[5]
    def E(f):
        return 6*((f(Z)+f(I))/2-J(f)(I))
    def tar(y,g,h):
        return [y**(j+1)/(j+1)+g*E(X**j)+h*T(X**j)(y)for j in range(6)]+[
            g/2+h,h*Q0(y),h*R(y),h*S(y)]
    A.append(sq(7,6,tar(w,Z,hw)[:7]))
    assert [len(a)for a in A]==list(range(1,8))
    assert all(abs((y-x).v)>B(".095")for j,y in enumerate(Y)for x in Y[:j])
    assert all(abs(t.v)>B(".003")for t in hh[2:])
    guard(P4[2]);guard(Q0[2]);guard(S[3])
    p0=fit([Z,*Y[2:6]],[Z,*hh[2:6]])
    VV=Q0-(T(p0)-6*p0(I))
    assert 0 in VV[2].v and 0 in (VV[1]+rat(71,100)).v
    assert 0 in A[-1][-1].v and abs(A[-1][-1].v)<B("1e-90")
    features=[powv(Y,j)for j in range(6)]+[g]+[[y**j*h for y,h in zip(Y,hh)]for j in range(3)]
    for j,row in enumerate(A):
        errs=[dp(row,f)-t for f,t in zip(features,tar(Y[j],g[j],hh[j]))]
        assert len(errs)==10 and all(0 in t.v and abs(t.v)<B("1e-90")for t in errs)
    print("True physical orientation %d: all 70 original reads, live quadratic physical Q, exact zero seventh self and gaps >.095."%orientation)

if __name__=="__main__":
    H=shape()
    physical(H,1)
    physical(H,-1)
