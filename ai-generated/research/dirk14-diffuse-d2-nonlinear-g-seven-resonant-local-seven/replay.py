#!/usr/bin/env python3
import sys,runpy,sympy as S
from contextlib import redirect_stdout
from io import StringIO
from hashlib import sha256
from pathlib import Path
P=Path(__file__).resolve().parents[1]/"dirk14-diffuse-d2-nonlinear-rank-three-five"
ms=P/"SHA256SUMS"
assert sha256(ms.read_bytes()).hexdigest()=="1a5f942193d82d93fcae77aea0e00e01cf2f4b6481ad2940d13d71a3274e4c72"
for l in ms.read_text().splitlines():
    a,f=l.split(maxsplit=1);assert sha256((P/f).read_bytes()).hexdigest()==a
sys.path.insert(0,str(P))
with redirect_stdout(StringIO()) as z: U=runpy.run_path(str(P/"replay.py"))
assert z.getvalue()==(P/"expected.txt").read_text()
x,t,a0,xs,N=(U[k]for k in ("a","t","p","xs","n"))
rs=a0.real_roots();assert len(rs)==1
al=rs[0]
K=S.QQ.algebraic_field(al)
def elt(x0):return K.convert(x0)
def old(x0):
    v=N(x0)
    return elt(v.subs(x,al))
def pol(v):
    if isinstance(v,S.Poly):v=v.as_expr()
    if hasattr(v,"subs"):v=v.subs(x,al)
    return S.Poly(v,t,domain=K)
Y=pol(t)
def ev(p,a):
    s=K.zero
    for v in p.rep.to_list():s=s*a+v
    return s
def wb(v):
    z=U["ab"](0)
    for c in v.to_list():z=z*U["alar"]+U["ab"](c)
    return z
def nz(v):
    assert v and 0 not in wb(v),v
    return v
def hull(v):
    p=pol(1)
    for a in v:p*=Y-pol(K.to_sympy(a))
    return p
def fit(z,v):
    return sum((L.mul_ground(c/nz(ev(L,x)))for i,(x,c) in enumerate(zip(z,v))
        for L in [hull(z[:i]+z[i+1:])]),pol(0))
def dot(a,b):
    assert len(a)==len(b)
    return sum((x*y for x,y in zip(a,b)),K.zero)
def pow(y,j):return y**j if j else K.one
def prim(j,y):return y**(j+1)/elt(j+1)
def row(z,v):
    return [sum((c*w for c,w in zip(L.rep.to_list()[::-1],v)),K.zero)/nz(ev(L,x))
         for i,x in enumerate(z)for L in [hull(z[:i]+z[i+1:])]]
ys=list(map(elt,xs))
gs=[old(z)for z in (0,S.Rational(1,6),x,U["B"],U["D"])]
H=pol(sum(N(S.Poly(U["HH"],t).nth(j))*t**j for j in range(2)))
S0=pol(sum(N(S.Poly(U["S0"],t).nth(j))*t**j for j in range(3)))
A=[[old(a)for a in U["T"][i]]for i in range(5)]
assert not A[4][4]
ps=[pol(S.Poly.from_list(U["pS"][j][::-1],t))for j in range(5)]
ps.append(fit(ys[1:],[(dot(A[i],[z**5 for z in ys[:i+1]])-prim(5,ys[i]))/nz(gs[i])
                       for i in range(1,5)]))
assert ps[5].degree()==3
P=lambda f:sum((p.mul_ground(elt(f.nth(j)))for j,p in enumerate(ps)),pol(0))
F5=hull(ys);r=fit(ys,gs)
J=r.integrate();T=J.integrate()
U0=H-P(r)
D=P(Y*r)-Y*P(r)-S0+Y*H
assert D.degree()==3 and D.gcd(T).degree()==0
C=F5.integrate();V=P(F5)
E=D**2*F5*J-T*D*F5*U0+(D*C+T*V)*(T-D*r)
g=(4066191981*x*x/S.Integer(5707520)+S.Rational(150099377,26601120)
     -7407928491*x/S.Integer(82759040))
y6=old(g)
Q=Y**4*(Y-1)**2*(Y-S.Rational(2,3))**2*(Y-S.Rational(3,4))**2*(Y-S.Rational(4,3))**4
assert E.degree()==15 and E== (Q*(Y-pol(K.to_sympy(y6)))).mul_ground(nz(elt(E.LC())))
B=U["ab"]
assert B("10.14")<wb(y6)<B("10.15")
g6=ev(T,y6)/nz(ev(D,y6))
assert B("2.20")<wb(g6)<B("2.21")
ys.append(y6);gs.append(g6)
A.append(row(ys,[prim(j,y6)+g6*ev(p,y6)for j,p in enumerate(ps)]))
assert B("1.88")<wb(A[-1][-1])<B("1.90")
Q2=fit(ys[1:],[dot(w,[g*y*y for g,y in zip(gs[:i+1],ys[:i+1])])/nz(gs[i])
                for i,w in enumerate(A)if i])
assert Q2.degree()==4
for i,w in enumerate(A):
    for j,p in enumerate(ps):assert dot(w,[pow(y,j)for y in ys[:i+1]])==prim(j,ys[i])+gs[i]*ev(p,ys[i])
    for j,p in enumerate((H,S0,Q2)):
        assert dot(w,[g*pow(y,j)for g,y in zip(gs[:i+1],ys[:i+1])])==gs[i]*ev(p,ys[i])
print("Exact separated sixth with cubic P5, live height/tap and all 36 scalar and 18 marked original comparisons; all polar pivots excluded in the fixed five.")
F6=hull(ys);r=fit(ys,gs)
r1=(Y*r).rem(F6)
a5=nz(elt(r.nth(5)));rho=elt(r1.nth(5))/a5;nz(ev(F6,rho))
e=r1-r.mul_ground(rho)
U0=H-P(r);Ue=S0-H.mul_ground(rho)-P(e)
c=nz(ev(Ue,rho))
l,R=(Ue-pol(K.to_sympy(c))).div(Y-pol(K.to_sympy(rho)))
assert R.is_zero and l.degree()==1 and elt(l.nth(1))==-K.one
assert e.integrate()==l*e+r.mul_ground(c)
assert U0.mul_ground(c)==(Y-pol(l.nth(0)))*Ue
assert U0*e.integrate()==Ue*r.integrate()
q4=nz(elt(Q2.nth(4)))
assert B("1.72")<wb(q4)<B("1.73")
print("The actual sixth is resonant: ell prime = -1, zero-self low seventh contact identically dependent, and actual Q2 has live quartic coefficient.")
y7=elt(3)
for y in ys:nz(y7-y)
g7=nz(ev(r.integrate(),y7)/nz(ev(U0,y7)))
assert B(".675")<wb(g7)<B(".677")
A7=row(ys,[prim(j,y7)+g7*ev(p,y7)for j,p in enumerate(ps)])
L5=hull(ys[1:])
delta=ev(Q2,y7)-dot(A7,[g*y*y for g,y in zip(gs,ys)])/g7
s=nz(delta/nz(q4*ev(L5,y7)-y7*delta))
assert B("-.786")<wb(s)<B("-.785")
lam=pol(1)+Y.mul_ground(s)
V7=lam*Q2-L5.mul_ground(s*q4)
assert V7.degree()<=4
ys.append(y7);gs.append(g7);A.append(A7+[K.zero])
for y in ys:assert abs(wb(nz(ev(lam,y))))>B(".046")
P6=fit(ys[1:],[ev(lam,ys[i])*(dot(w,[y**6 for y in ys[:i+1]])-prim(6,ys[i]))/nz(gs[i])
                for i,w in enumerate(A)if i])
w=[elt(j*(-1)**(j+1))for j in range(1,8)]
raw=[[w[i]*a/w[j]for j,a in enumerate(row0)]+[K.zero]*(6-i)for i,row0 in enumerate(A)]
for i,row0 in enumerate(raw):
    assert all(not a for a in row0[i+1:])
    y=ys[i]
    for j,p in enumerate(ps):
        assert dot(row0,[b*pow(z,j)for b,z in zip(w,ys)])==w[i]*(prim(j,y)+gs[i]*ev(p,y))
    assert dot(row0,[b*z**6 for b,z in zip(w,ys)])==w[i]*(prim(6,y)+gs[i]*ev(P6,y)/ev(lam,y))
    for j,p in enumerate((lam*H,lam*S0,V7)):
        assert dot(row0,[b*g*pow(z,j)for b,g,z in zip(w,gs,ys)])==w[i]*gs[i]*ev(p,y)/ev(lam,y)
assert not raw[6][6]
print("Exact local affine seventh at Y=3, live marked amplitude and all 49 scalar plus 21 marked comparisons on signed raw rows.")
print("Local signed weights only. No global scalar rule, old attach, rank-four W8, eighth, or ordinary width result.")
