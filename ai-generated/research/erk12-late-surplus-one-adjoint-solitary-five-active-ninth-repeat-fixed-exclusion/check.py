"""Exact anchor elimination using pinned nonsingular profile equations."""
import contextlib
import io
import runpy
from pathlib import Path
import sympy as s
from flint import nmod_poly as Mod
prev=Path(__file__).resolve().parent.parent/"erk12-late-surplus-one-adjoint-solitary-five-active-ninth-repeat-finite-active-clocks"/"check.py"
with contextlib.redirect_stdout(io.StringIO()):
    d=runpy.run_path(str(prev))
X,Y,R,g,k,a,eta,comb,eq,lc,cc=[d[n] for n in ("X","Y","R","g","k","a","eta","comb","eq","C1","C0")]
rho=d["rho"];Q=d["Q"];G0=d["G0"];M=d["M"];JQ=d["JQ"];H=d["H"]
x0=d["x"]
alpha=s.symbols("alpha")
T=G0-rho*JQ+alpha*M
assert s.cancel(T.subs(X,0))==0 and s.cancel(T.subs(X,Y))==0
assert s.Poly(T,X).degree()<=5
assert s.cancel(T.subs(X,x0)-rho*H.subs(X,x0))==0
assert s.cancel(s.integrate(T,X).subs(X,0))==0
print("The true grade-five input has nonzero model T, with T(0)=T(Y)=0 and T(x)=rho H(x). The further I_T(Y)=0 from physical truth gives the double-root bound.")
x=Y*(Y-2)*(2*Y-5)/(3*Y**2-15*Y+20);C=6*Y**4-60*Y**3+225*Y**2-360*Y+200
vy=-Y**3*(Y**2-10*Y+20)/(4*C);uy=(Y-2)*vy
U=Y**3*(Y-2)*(Y-1)*(Y**2-6*Y+10)**2/(2*C);J=lambda z:z**3*(3*z*z-15*z+20)/48;ky=J(Y)-5*U/4
def terms(f):
 a,b=s.cancel(f).as_numer_denom()
 return [s.Poly(z,X,Y).terms() for z in (a,b)]
gt,kt=terms(g),terms(k)
for p in (1321,10000019):
 assert s.isprime(p)
 t=Mod([0,1],p);one=Mod([1],p);zero=Mod([0],p);iv=lambda n:pow(int(n)%p,-1,p);cv=lambda n:int(s.numer(n))*iv(s.denom(n))%p
 fixed=132*t**5-330*t**4+300*t**3-120*t*t+20*t-1
 nodes=[int(a) for a,m in fixed.roots() if m==1]
 assert fixed.degree()==5 and len(set(nodes))==5 and 0 not in nodes and 1 not in nodes and iv(2) in nodes
 def py(f):return Mod([cv(c) for c in s.Poly(f,Y).all_coeffs()[::-1]],p)
 def evpoly(f,r):
  q=zero
  for (i,j),c in s.Poly(f,Y,R).terms():q+=cv(c)*pow(r,j,p)*t**i
  return q
 Crows={}
 for w in nodes:
  for z in [1]+nodes:
   if w==z:continue
   r=z*iv(w)%p;l=evpoly(lc,r);q=evpoly(cc,r)
   assert (l.degree(),q.degree())==(26,27)
   assert l.gcd(q)==one
   Crows[(w,z)]=(l,q)
 assert len(Crows)==25
 print(f"{p}: all 25 second fixed-node ratios (including endpoint) have coprime degree-26/27 coefficient polynomials.")
 for mode in ('e','x'):
  misses=[];bad=[];counts=0
  for w in nodes:
   for a0 in [1]+nodes:
    if w==a0 or (mode=='e' and w==iv(2) and a0==1):continue
    r0=a0*iv(w)%p
    f=t-2*iv(r0) if mode=='e' else (2-3*r0)*t**2+(-9+15*r0)*t+10-20*r0
    assert f.degree()==(1 if mode=='e' else 2)
    def inv(z):
     if not isinstance(z,Mod):z=int(z)*one
     gg,a,_=z.xgcd(f)
     if gg!=one:raise ValueError(repr(gg))
     assert (a*z)%f==one
     return a%f
    def rat(z):
     a,b=s.cancel(z).as_numer_denom()
     return py(a)*inv(py(b))%f
    try:
     xx=rat(x);uy0=rat(uy);ky0=rat(ky);sc=w*inv(t)%f
     JJ=lambda z:(z**3*(3*z*z-15*z+20)*iv(48))%f
     FF=lambda z:(z*(132*z**5-330*z**4+300*z**3-120*z*z+20*z-1))%f
     de=FF(2*sc)*inv(JJ(2*one))%f;dx=FF(xx*sc%f)*inv(JJ(xx))%f
     slope=(dx-de)*inv(xx-2)%f;dm=lambda z:(de+(z-2)*slope)%f
     q1=(FF(sc)-JJ(one)*dm(one))*4%f;qy=-ky0*dm(t)*inv(uy0)%f
     Am=lambda z:(q1*(z-xx)*(z-t)*inv((one-xx)*(one-t)%f)+qy*(z-one)*(z-xx)*inv((t-one)*(t-xx)%f))%f
    except ValueError as e:misses.append((w,a0,'guard of first scale',str(e)));continue
    def er(terms,b):
     a,d=[sum([(cv(c)*b**i*t**j)%f for (i,j),c in q],zero)%f for q in terms]
     return a*inv(d)%f
    for z in [1]+nodes:
     if z==w:continue
     l,q=Crows[(w,z)]
     try:
      b=-q*inv(l)%f
      ub=er(gt,b)*inv(b-xx)%f;kb=er(kt,b)
      expr=(Am(b)*ub+dm(b)*kb-FF(sc*b%f))%f
      h=f.gcd(expr)
      if h!=one:bad.append((w,a0,z,repr(h)))
      else:counts+=1
     except ValueError as e:misses.append((w,a0,z,str(e)))
  expected=120 if mode=="e" else 125
  assert counts==expected and not misses and not bad,(p,mode,counts,misses,bad)
  print(f"{p}, fixed {mode}: all {counts} anchor/second-node cases have unit leading degrees, denominators and marker; excluded.")
print("Both fixed-exception placements excluded by exact good-reduction contradictions. The both-nonfixed case remains separate.")
