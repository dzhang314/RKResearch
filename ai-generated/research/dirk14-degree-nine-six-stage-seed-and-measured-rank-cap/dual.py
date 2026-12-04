import sympy as S
from functools import cache
from math import prod
x,a=S.symbols("x a");Q=S.Rational;M=S.Matrix
def build(c):
 N=prod(x-t for t in c);w=[S.integrate(S.div(N,x-t,x)[0],(x,0,1))/S.diff(N,x).subs(x,t)for t in c]
 z=[1/(w_i*S.diff(N,x).subs(x,t))for t,w_i in zip(c,w)]
 g=[w_i*zz**2*t**2 for w_i,zz,t in zip(w,z,c)];r=sum(ww*t for ww,t in zip(g,c))/sum(g)
 j=sym_pilot(r)
 return w,z,r,j
def sym_pilot(r):
 I=lambda f:S.integrate(f,(x,0,x))
 F=lambda f:S.factor(a*f.subs(x,r)-S.integrate(S.div(f-f.subs(x,r),x-r,x)[0],(x,0,1)))
 t=x*(x-1)*(2*x-1);q=x*(x-1)*(5*x*x-5*x+1)
 return S.factor_list(F(t)*F(I(q))-F(q)*F(I(t)))[1][0][0]
def core(c,w,z,r,R):
 y=[1-t for t in c];hq=[v*t*(t-r)for v,t in zip(z,c)];kq=[v*yy*(t-R)for v,t,yy in zip(z,c,y)]
 h=[v*c[1]**3/(6*hq[1])for v in hq];k=[v*y[-2]**3/(6*kq[-2])for v in kq]
 n=6;A=S.zeros(n)
 for i in range(3):
  ix=list(range(i+1));ks=list(range(i+1));zs=[c[i]**(l+1)/(l+1)+(h[i]if l==2 else 0)for l in ks]
  vals=M([[c[j]**l for j in ix]for l in ks]).inv()*M(zs)
  for j,zv in zip(ix,vals):A[i,j]=zv
 for j in range(n):
  ix=list(range(max(3,j),n));ks=list(range(len(ix)))
  zs=[w[j]*(y[j]**(l+1)/(l+1)+(k[j]if l==2 else 0))-sum(w[i]*A[i,j]*y[i]**l for i in range(3))for l in ks]
  vals=M([[w[i]*y[i]**l for i in ix]for l in ks]).inv()*M(zs)
  for i,zv in zip(ix,vals):A[i,j]=zv
 return A,h,k
