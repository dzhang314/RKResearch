"""Corrected ratio at a changed origin and exact terminal determinant."""
import sympy as s
from flint import nmod_poly as Mod
X,Y,x,y,l=s.symbols("X Y x y l")
D=lambda v:3*v*v-15*v+20
B=X**2*(X-2)**2/4;J=X**3*D(X)/48
# Lift T0 from the parallel proof, avoiding division by A_lambda at a changed origin.
K0=-X**2*(6*X**2-23*X+21)/12
T0=X**2*(X-1)*(X-2)*(X-x)
h=T0/X**2;kk=K0/X**2
d0=s.factor(12*h.subs(X,2))
d1=s.factor(d0+12*s.diff(h,X).subs(X,2)) # derivative k at2 = -1/12
d=d0+d1*(X-2);q=s.cancel((T0-K0*d)/B)
# All actual values below measured per nonzero u. This only divides by X−x, X−2, X−1.
delta_over_u=-l*(X-1)/(X-x);B_over_u=1-delta_over_u
J_over_u=X*D(X)/(12*(X-2)**2)*B_over_u
k_over_u=J_over_u+s.Rational(5,4)*(X-x)*delta_over_u
chi_over_u=k_over_u-(X+7)/4
h_over_u=s.Rational(5,4)*(X-x)*delta_over_u
G0_over_u=X*(X-2)*delta_over_u/4+(-5*X+6-x)*h_over_u/5
ratio=s.cancel((G0_over_u-(x-2)*(q+d*chi_over_u)/(4*D(x)))/((X-1)*(X-x)))
expect=l*x/(4*(X-x))-l*(3*x-8)/D(x)+(l-x+2)/((X-2)*D(x))
assert s.cancel(ratio-expect)==0
# λ=-x at b=0; compare ratio at y,0.
relation=x*D(x)*(y-2)-4*(1-x)*(y-x)
assert s.cancel((ratio.subs({X:y,l:-x})-ratio.subs({X:0,l:-x}))*(-4*D(x)*(y-x)*(y-2)/y)-relation)==0
xY=Y*(Y-2)*(2*Y-5)/D(Y)
yX=(2*x*D(x)-4*x*(1-x))/(x*D(x)-4*(1-x))
yY=s.factor(yX.subs(x,xY))
C=6*Y**4-60*Y**3+225*Y**2-360*Y+200
T=s.Poly(s.cancel(s.factor((yY-Y)).as_numer_denom()[0]/(-Y)),Y,domain=s.ZZ).as_expr()
assert s.degree(T,Y)==9 and s.Poly(T,Y).LC()==24
print('The corrected ratio is valid at the origin without dividing by the vanished linear factor; finite scale candidates have degrees four and nine.')
for p in (1321,10000019):
 assert s.isprime(p)
 V=Mod([0,1],p);one=Mod([1],p);zero=Mod([0],p);iv=lambda n:pow(int(n)%p,-1,p)
 def py(f):return Mod([int(s.numer(c))*iv(s.denom(c)) for c in s.Poly(f,Y).all_coeffs()[::-1]],p)
 fx=132*V**5-330*V**4+300*V**3-120*V**2+20*V-1
 nodes=[int(a) for a,m in fx.roots() if m==1]
 assert fx.degree()==5 and len(set(nodes))==5 and 0 not in nodes and 1 not in nodes
 for typ,f0 in [('quartic',C),('repeat',T)]:
  f=py(f0);assert f.degree()==s.degree(f0,Y) and int(f[f.degree()])!=0
  def inv(u):
   g,v,_=u.xgcd(f)
   assert g==one and (v*u)%f==one
   return v%f
  def rat(g):
   a,b=s.cancel(g).as_numer_denom();return py(a)*inv(py(b))%f
  xx,yy=rat(xY),rat(yY)
  for z in [V,xx,yy,xx-1,xx-2,yy-1,yy-2,yy-xx]:inv(z%f)
  def mul(c,d):
   out=[zero for _ in range(len(c)+len(d)-1)]
   for i,a in enumerate(c):
    for j,b in enumerate(d):out[i+j]=(out[i+j]+a*b)%f
   return out
  Q=mul(mul([zero,one],[-one,one]),mul([-2*one,one],[-xx,one]))
  JJ=[zero]+[a*iv(i+1)%f for i,a in enumerate(Q)]
  G0=mul(mul([zero,one],mul([-2*one,one],[-2*one,one])),mul([-xx,one],[-xx,one]))
  G0=[a*inv(4*(one-xx))%f for a in G0]
  M=mul(Q,[-yy,one])
  from functools import lru_cache
  for w in nodes:
   scale=w*inv(V)%f
   F=[zero,-scale,20*scale**2,-120*scale**3,300*scale**4,-330*scale**5,132*scale**6]
   cols=[(c+[zero]*(7-len(c)))[1:7] for c in ([zero]+G0,JJ,[zero]+JJ,M,[zero]+M,F)]
   mat=[[c[i]%f for c in cols] for i in range(6)]
   @lru_cache(None)
   def det(i,mask):
    if i==6:return one
    a=zero;sgn=1
    for j in range(6):
     if mask>>j&1:a=(a+sgn*mat[i][j]*det(i+1,mask^(1<<j)))%f;sgn=-sgn
    return a
   inv(det(0,63))
  print(f'{p}, {typ}: full candidate degree, all 5 interior fixed w choices have unit guards and marker determinants.')
print('The fifth active changed origin after a nonzero eighth-row label is excluded in the stage-ten first-truth chart.')
