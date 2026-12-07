"""Actual ninth-repeat statuses: homogeneous truth-row rank and exact dirty primitive elimination."""
import contextlib
import io
import runpy
import sympy as s
from pathlib import Path
prev=Path(__file__).resolve().parent.parent/'erk12-late-surplus-one-adjoint-solitary-five-active-ninth-repeat-next-profile'/'check.py'
with contextlib.redirect_stdout(io.StringIO()):d=runpy.run_path(str(prev))
X,Y,v,k,x,B,IQ,Gt,E0,E2,linear,simp,vy,ky,AA,Dy,Gn,U,H=[d[n] for n in ('X','Y','v','k','x','B','IQ','Gt','E0','E2','linear','simp','vy','ky','AA','Dy','Gn','U','H')]
LQ=IQ-(X-x)*(X-2)*v+4*k/5
E3=linear((X-Y)*LQ+Gt*IQ.subs(X,Y)/B.subs(X,Y))
lam=simp(U/((Y-1)*(Y-2)*vy));E4=linear(-(X-x)*AA+(Y-x)*Dy+(Y-x)*Gn+H.subs(X,Y)*Gt/B.subs(X,Y)-lam*(X-1)*(X-2)*(X-x)*v)
rows=[[simp(q.subs(X,Y)) for q in E] for E in (E0,E2,E3,E4)]
assert all(s.cancel(row[2])==0 and s.cancel(row[0]*vy+row[1]*ky)==0 for row in rows)
assert s.Poly(s.gcd_list([r[1].as_numer_denom()[0] for r in rows]),Y).degree()==0
G=s.Poly(d['guard'],Y,domain=s.QQ).sqf_part()
for E in (E3,E4):
 for value in E:
  den=s.Poly(value.as_numer_denom()[1],Y,domain=s.QQ).sqf_part()
  assert den.gcd(G).degree()==den.degree()
print("After truthful ninth: four original homogeneous equations annihilate the old pair and their k-coefficient numerators have gcd one. No independent new profile at Y, or dirty nonzero mark there.")

# Dirty repeat at fourth clock: actual slope fitting.
X,x,y,V,v,k=s.symbols('X x y V v k')
simp=lambda t:s.factor(s.cancel(t))
P=X**2*(X-2)/4;B=(X-2)*P;H=s.integrate(B,X);J=5*H/4;K=-X**2*(6*X**2-23*X+21)/12
Q=X*(X-1)*(X-2)*(X-x);M=(X-y)*Q;u=(X-2)*v;chi=k-(X+7)*u/4
uy=(y-2)*V;delta=uy-B.subs(X,y);ky=J.subs(X,y)+5*(y-x)*delta/4;U=-(y-x)*delta
def mom(f):
 p=s.Poly(f,X);t=p.nth
 assert p.degree()<=4 and t(0)==0
 return s.integrate(f,X)+(2*t(1)+s.Rational(4,3)*t(2)+(2-X)*t(3))*v+4*t(4)*(chi-(s.Rational(4,3)+X**2-2)*v)/5
Fs=[K,s.cancel(X*B-X*Q/4),s.cancel(X**5-X*Q)]
outs=[mom(f)+add for f,add in zip(Fs,[v,-2*v/3,-X**6/6+8*v])]
def sub(z,va,ka):return {X:z,v:va,k:ka}
rows=[]
for j,o in enumerate(outs):
 assert s.cancel(s.diff(o,v).subs(X,2))==0
 de=simp(o.subs(sub(2,0,J.subs(X,2)),simultaneous=True)/J.subs(X,2));dx=simp(o.subs(sub(x,0,J.subs(X,x)),simultaneous=True)/J.subs(X,x))
 d=simp(de+(y-2)*(dx-de)/(x-2))
 oy=simp(o.subs(sub(y,V,ky),simultaneous=True)+[U*(x+7)/4,-x*U,0][j]);a=simp((oy-d*ky)/uy)
 rows.append((a,d))
Yvals=[a*(y-2)*v+d*k for a,d in rows]
F1=s.cancel(X*B-M/4);F2=s.cancel(X**5-M)
ell=simp(mom(Q/Q.subs(X,y)).subs(X,y));AA=4*(k-J.subs(X,y))/5;Gy=ell*delta;Gx=AA-Gy
U9=H.subs(X,y)-4*k/5
E0=Yvals[0]-v-mom(K).subs(X,y)+(x+7)*Gx/4-(4*y-5*x-7)*Gy/4
E1=Yvals[1]+2*v/3-mom(F1).subs(X,y)-x*Gx-y*Gy
E2=Yvals[2]-mom(F2).subs(X,y)+y**6/6-8*v
E3=(y-x)*U9-2*ell*U-(y-x)*U*v/V
Es=[E0,E1,E2,E3]
rr=[]
for i,e in enumerate(Es):
 assert s.cancel(e.subs({v:V,k:ky},simultaneous=True))==0
 z=[simp(s.diff(e,z)) for z in (v,k)];rr.append(z)
# actual guards
G=s.Poly(x*y*(x-1)*(x-2)*(y-1)*(y-2)*(y-x)*V*delta*(3*x*x-15*x+20),x,y,V,domain=s.QQ)
def sat(f):
 f=s.Poly(s.cancel(f).as_numer_denom()[0],x,y,V,domain=s.QQ)
 if f.is_zero:return f
 while True:
  h=f.gcd(G)
  if h.total_degree()==0:return f
  f=f.exquo(h)
K2=sat(rr[2][1]);K3=sat(rr[3][1]);P2=s.Poly(-12*x*x+8*x*y+44*x-20*y-40,x,y,V,domain=s.QQ);P3=s.Poly(8*V+4*x*y*y-4*x*y-6*y**3+8*y*y,x,y,V,domain=s.QQ)
assert K2.monic()==P2.monic() and K3.monic()==P3.monic()
assert P2.as_expr().subs(x,s.Rational(5,2))!=0
print("Dirty repeat: exact guarded affine k slopes give y=(3x-5)(x-2)/(2x-5) and V=y*(3y^2-4y-2xy+2x)/4.")

# Two exact first compensated primitive equations.
X,x,y,V,Y,R=s.symbols('X x y V Y R');simp=lambda a:s.factor(s.cancel(a))
B=X**2*(X-2)**2/4;H=s.integrate(B,X);J=5*H/4
Q=X*(X-1)*(X-2)*(X-x);M=(X-y)*Q
# Dirty repeat: g values at clean first sites.
y0=(3*x-5)*(x-2)/(2*x-5);V0=y*(3*y*y-4*y-2*x*y+2*x)/4
gs=[(1-x)/4,0,0,(y-x)*(y-2)*V];sites=[1,2,x,y]
def cardinal(a):return X/a*s.prod((X-b)/(a-b) for b in sites if b!=a)
G=simp(sum(g*cardinal(a) for g,a in zip(gs,sites) if g!=0))
assert s.cancel(G-X*(-X+x)*(X-2)*(-4*V*X+4*V-X*y+y*y)/(4*y*(y-1)))==0
IM=simp(s.integrate(M,X).subs(X,Y).subs(y,y0));IG=simp(s.integrate(G,X).subs(X,Y).subs(V,V0).subs(y,y0))
p=s.Poly(s.cancel(IM.as_numer_denom()[0]/Y**2),x,Y,domain=s.QQ);q=s.Poly(s.cancel(IG.as_numer_denom()[0]/Y**2),x,Y,domain=s.QQ)
f=24*Y**3-165*Y**2+380*Y-300
r=s.Poly(s.resultant(p.as_expr(),q.as_expr(),x),Y,domain=s.QQ)
assert r.monic()==s.Poly(Y**2*(Y-2)**10*(Y**2-6*Y+10)**2*f,Y,domain=s.QQ).monic()
assert s.discriminant(Y**2-6*Y+10,Y)<0
assert s.Poly(s.gcd(p.as_expr().subs(Y,2),q.as_expr().subs(Y,2)),x,domain=s.QQ).monic()==s.Poly((x-2)**2,x,domain=s.QQ)
Gb=s.groebner([p.as_expr(),q.as_expr(),f],x,Y,domain=s.QQ)
assert [g.as_expr() for g in Gb.polys]==[x-s.Rational(5,2),f/24]
print("Both actual first compensated primitive equations: resultant has only Y=2 or cubic real candidates. Y=2 forces x=2; cubic exact Groebner basis forces x=5/2. Both excluded by original guards.")
print("Truthful and dirty ninth repeat excluded. A nonzero fourth label must have an independent nontruthful clean ninth repeat; first positive compensated score is row 10.")
