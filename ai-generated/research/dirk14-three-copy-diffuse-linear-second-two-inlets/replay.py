#!/usr/bin/env python3
from hashlib import sha256
from pathlib import Path
import sys
import sympy as S

base=Path(sys.argv[1]).resolve()if len(sys.argv)==2 else Path(__file__).resolve().parents[1]
old=base/"dirk13-two-free-copy-eight-bank"
man=(old/"SHA256SUMS").read_bytes()
assert sha256(man).hexdigest()=="c1af631fc070c8e10242c6934f521d24bc098f97835e4e963e856ff2746069fb"
for ln in man.decode().splitlines():
    digest,name=ln.split(maxsplit=1)
    assert sha256((old/name).read_bytes()).hexdigest()==digest
q=S.Rational
X,Y=S.symbols("X Y")
PP=lambda f:S.Poly(f,X,domain=S.QQ)
def int01(p):
    P=p.integrate()
    return P.eval(1)-P.eval(0)
def value(p,y):return S.sympify(p).subs(Y,y)
def check(u,v,erased):
    s=q(1,10)
    ys=[q(0),q(1),q(2),u,v,*[q(i,17)/s for i in range(1,8)]]
    xs=[s*y for y in ys]
    oldxs=[q(1),q(2,3),q(1,3)]
    alls=xs+oldxs
    assert len(set(alls))==15
    active=alls[:4]+alls[5:] if erased else alls
    assert len(active)==(14 if erased else 15)
    B=PP(S.prod(X-x for x in oldxs))
    L=PP(S.prod(X-x for x in xs[1:]))
    Om=PP(S.prod(X-x for x in active))
    Mi={x:int01(Om.exquo(PP(X-x))) for x in active}
    gs=[q(1,6),q(1,3),u**3/6]
    if erased:
        card=lambda x:B.eval(x)*L.diff().eval(x)
        mass={x:Mi[x]/Om.diff().eval(x) for x in active}
        w=S.Matrix([mass.get(x,0)for x in xs])
        gfun=PP(S.interpolate([(xs[i],gs[i-1]*w[i]*card(xs[i])) for i in range(1,4)],X))
        assert w[4]==0
    else:
        gs.append(v**3*(3*u-5)/(6*(3*u+1)))
        F=S.Matrix([[1,x,x*x,-g/x]for x,g in zip(xs[1:5],gs)])
        assert F.det()!=0
        ll0,ll1,ll2,eta=F.inv()*S.Matrix([g*Mi[x]/x for x,g in zip(xs[1:5],gs)])
        assert ll2!=0 and eta!=0
        mass={x:(Mi[x]+eta)/Om.diff().eval(x)for x in active}
        w=S.Matrix([mass[x]for x in xs])
        gfun=PP(ll0+ll1*X+ll2*X*X)
        assert sum(mass[x]*x**14 for x in alls)-q(1,15)==eta
    assert gfun.degree()==2 and all(mass.values())
    assert all(sum(mass[x]*x**j for x in active)==q(1,j+1)for j in range(14))
    assert sum(mass[x]*x**14 for x in active)!=q(1,15)
    G=S.Matrix([q(0),*[gfun.eval(x)/(B.eval(x)*L.diff().eval(x))for x in xs[1:]]])
    assert all(G[1:]) and [G[i]/w[i]for i in range(1,1+len(gs))]==gs
    assert all(sum(G[i]*B.eval(xs[i])*xs[i]**j for i in range(12))==0 for j in range(8))
    print("Scalar attachment:",len(active),"live distinct physical sites, exact degree thirteen and strict scalar next defect.")
    d3=3*Y/2
    d4=9*Y**2/5+3*(Y-1)*(Y-u)/(5*(2-u))
    m0=Y/2
    m1=Y**2/2-(Y-1)*(Y-u)/(2*(2-u))
    T=S.zeros(5,12)
    T[1,0],T[1,1]=q(1,2),q(1,2)
    T[2,0],T[2,1],T[2,2]=q(1,2),q(1),q(1,2)
    T[3,0],T[3,3]=u/2,u/2
    M=S.zeros(5,12)
    for i in range(4):
        for j in range(i+1):
            M[i,j]=w[i]*T[i,j]/w[j]
    if erased:
        a=S.Matrix([[y**j for y in ys[:4]]for j in range(4)]).inv()*S.Matrix([0,0,1,value(d3,v)])
        for j in range(4):M[4,j]=G[4]*a[j]/w[j]
        M[4,4]=value(m0,v)-(M*G)[4]/G[4]
        assert M[4,4]==0 and M[4,:4]!=S.zeros(1,4)
    else:
        a=(S.Matrix([[y**j for y in ys[:5]]for j in range(5)]).inv()
           *S.Matrix([v,v*v/2,v**3/3+gs[3],v**4/4+gs[3]*value(d3,v),v**5/5+gs[3]*value(d4,v)]))
        for j in range(5):M[4,j]=w[4]*a[j]/w[j]
    D=S.diag(*ys)
    d5=S.interpolate([(ys[i],((M*(D**5*w))[i]-w[i]*ys[i]**6/6)/G[i])for i in range(1,5)],Y)
    m2=S.interpolate([(ys[i],(M*(D**2*G))[i]/G[i])for i in range(1,5)],Y)
    assert all(M[i,j]==0 for i in range(5)for j in range(i+1,12))
    for j,p in enumerate([0,0,1,d3,d4,d5]):
        assert M*(D**j*w)==S.Matrix([w[i]*ys[i]**(j+1)/(j+1)+G[i]*value(p,ys[i])for i in range(5)])
    for j,p in enumerate([m0,m1,m2]):
        assert M*(D**j*G)==S.Matrix([G[i]*value(p,ys[i])for i in range(5)])
    assert G[3]!=w[3]*ys[3]/6 and G[4]!=w[4]*ys[4]/6
    D6=M*(D**6*w)-S.Matrix([w[i]*ys[i]**7/7 for i in range(5)])
    for p in (D6,M*(D**3*G)):
        assert p[0]==0
        pn=PP(S.interpolate([(xs[i],p[i]*B.eval(xs[i])*L.diff().eval(xs[i]))for i in range(1,5)],X))
        out=[0,*[pn.eval(x)/(B.eval(x)*L.diff().eval(x))for x in xs[1:]]]
        assert out[:5]==list(p)
        assert all(sum(out[i]*B.eval(xs[i])*xs[i]**j for i in range(12))==0 for j in range(4))
    pre=S.Matrix.hstack(*[D**j*w for j in range(7)],*[D**j*G for j in range(4)])[:11,:]
    assert pre.det()!=0 and (B*B.diff()).eval(xs[-1])!=0
    print("Actual five reverse rows:",(u,v),"erased v:",erased,"45 raw identities, high targets, rank 11 and restore pivot.")
check(q(3),q(3,2),False)
check(q(-1,3),q(1,4),True)
