#!/usr/bin/env python3
from hashlib import sha256
from pathlib import Path
import sys
import sympy as S

base=Path(sys.argv[1]).resolve()if len(sys.argv)==2 else Path(__file__).resolve().parents[1]
leaf=base/"dirk14-three-copy-diffuse-generic-regular-sixth-cap"
manifest=(leaf/"SHA256SUMS").read_bytes()
assert sha256(manifest).hexdigest()=="6f853dde3338bb10305ef870b68ed036dd3a1e8451c3728aba995e7dccd5d9a2"
for ln in manifest.decode().splitlines():
    dig,name=ln.split(maxsplit=1)
    assert sha256((leaf/name).read_bytes()).hexdigest()==dig
src=(leaf/"replay.py").read_text()
stop="v=-B/(2*A)"
assert src.count(stop)==1
ns={"print":lambda *a,**k:None}
exec(compile(src.split(stop)[0],str(leaf/"replay.py"),"exec"),ns)
globals().update({x:y for x,y in ns.items()if x!="print" and not x.startswith("__")})
def unit(a,b):
    q,r0=divmod(a,b)
    assert q and q.is_constant() and not r0
aa,cc=A*g*g,C*g*g
def nm(e):return e.a*(e.a-l*e.b)+c*e.b*e.b
L1,L2,L3=pr-6*pt,pr**2-6*pt,pr**3-6*pt
D10=pr**3*(pr-2)*(pu-1)+(12*pr*pt-6*pt)*(pu-pr)
safe=pr*pt*pu*(pr-1)*(pu-1)*(pr-pu)*D10
for e in (aa,cc):
    for x in (e.a,e.b):
        assert all(not(safe%f)for f,m in x.d.factor()[1])
P1=next(f for f,m in nm(aa).n.factor()[1]if f.total_degree()==7)
P13=pr**3+pr**2*pu-6*pt*(pu+1)
unit(nm(aa).n,L1*L2**2*L3**3*P1**2*pu**8)
unit(nm(cc).n,L1*L2**4*L3**5*P13**2*pu**10)
unit(nm(aa).d,pt*D10**4*pr**7*(pr-1)**8)
unit(nm(cc).d,pt*D10**4*pr**7*(pr-1)**8)
cross=aa.a*cc.b-aa.b*cc.a
P8=next(f for f,m in cross.n.factor()[1]if f.total_degree()==8)
unit(cross.n,L1*L2**2*L3**3*(pr**3-pr**2*pu+6*pt*(pu-1))*P8*pu**7)

R,T,U=S.symbols("r t u")
def expr(p):
    return sum(S.Rational(str(c))*R**int(i)*T**int(j)*U**int(k)for (i,j,k),c in p.terms())
def coeff_leaf(q):
    num=S.fraction(S.cancel(expr(q).subs(U,(6*T-R**3)/(R**2-6*T))))[0]
    factors=S.factor_list(num,T)[1]
    assert len(factors)==2 and any(S.cancel(f/(6*T-R**3)).is_Rational for f,m in factors)
    return next(f for f,m in factors if S.degree(f,T)>1)
p4,p2=coeff_leaf(P1),coeff_leaf(P8)
assert S.degree(p4,T)==4 and S.degree(p2,T)==2
Rfin=S.cancel(S.resultant(p4,p2,T)/(R**12*(R-1)**8))
assert Rfin.is_Rational and Rfin!=0
print("Nonmatched fourth: the cleared constant, leading coefficient and common-root cross have no simultaneous zero.")

r,u=K(pr),K(pu)
for m in (1,2,3):
    t=r**m/6
    a=(r**3/6-t)/(r-1); b=(r**3/3-r*r/2+t)/(r*(r-1))
    R0=[r-a-b,a,b]
    d3=lit([O,r],[3*O/2,(a+b*r**3-r**4/4)/t])
    m0=lit([O,r],[O/2,a/(6*t)+b])
    F3=hull([Z,O,r])
    g=(u*val(F3,u)/(m+1)-val(J(F3),u))/(val(d3,u)-1-r)
    xs=[Z,O,r,u];gs=[Z,O/6,t,g]
    R1=taps(xs,[u,u*u/2,u**3/3+g,u**4/4+g*val(d3,u)])
    assert dot(R1,gs)==g*val(m0,u)
    d4=lit(xs[1:],[9*O/5,(a+b*r**4-r**5/5)/t,(dot(R1,[x**4 for x in xs])-u**5/5)/g])
    m1=lit(xs[1:],[O/2,a/(6*t)+r*b,dot(R1,[x*h for x,h in zip(xs,gs)])/g])
    F4=hull(xs);p=lit(xs,gs)
    def SC(f):
        M=[]
        for a,D in zip(f,[[],[],[O],d3,d4]):M=add(M,sc(D,a))
        return M
    J0=sub(J(sh(p)),sh(J(p)))
    S0=add(sub(sub(SC(sh(p)),sh(SC(p))),m1),sh(m0))
    N0=mul(J(p),mul(S0,S0))
    N1=mul(mul(J0,S0),sub(SC(p),m0))
    NF=sub(mul(J(F4),S0),mul(J0,SC(F4)))
    NP=add(J0,mul(S0,p))
    E4=sub(mul(F4,sub(N0,N1)),mul(NF,NP))
    for x in (Z,Z,Z,Z,O,O,r,r,u,u):E4=divmonic(E4,x)
    assert len(E4)==3
    if m==1:
        unit(E4[0].n,(pr+3*pu+1)*pu**2*(pr+1)**5)
        assert (K(g.n.subs({"r":-1}),g.d.subs({"r":-1})))==u**3/6
    elif m==2:
        unit(E4[0].n,pr**3*pu**3)
    else:
        unit(E4[0].n,(pr+1)*pr**2*pu**3)
        assert (K(g.n.subs({"r":-1}),g.d.subs({"r":-1})))==u/6
print("Matched fourth: each genuinely departing monomial branch has a nonzero actual constant term or stays matched to another monomial.")
