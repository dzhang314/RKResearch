"""Independent end interpolation in homogeneous coordinates, including the complete quartic quotients."""
from geometry import *
import literal_fourth as lf
a0=SourceFileLoader('oddSixActualEven',str(R/'sdirk-eight-depth-nine-unequal-ratios-finite-diagonals/direct.py')).load_module()
def mul(a,b):return [sum((a[i]*b[j-i]for i in range(max(0,j-len(b)+1),min(j+1,len(a)))),C.constant(0))for j in range(len(a)+len(b)-1)]
def eud(a,b):
 a=a[:];r=[None]*(len(a)-len(b)+1);assert b[-1]==1
 while len(a)>=len(b):
  i=len(a)-len(b);h=a[-1];r[i]=h
  for j,c in enumerate(b):a[i+j]-=h*c
  assert a.pop().is_zero()
 assert all(c.is_zero()for c in a);return r
def loc(s,rev):
 beta=1+2*s-s*s;k=4*s-beta*(2-s);t=k*(1+4*s-4*s*s)+4*s*s*(3*s-2);scale=k*beta*t;sites=[g*(1+j*s)for j in range(3)]
 if rev:sites=[1-x for x in sites]
 def lag(vals):
  cc=[mul([-sites[(i+1)%3],C.constant(1)],[-sites[(i+2)%3],C.constant(1)])for i in range(3)]
  return[sum((1,-2,1)[i]*cc[i][j]*vals[i]for i in range(3))for j in range(3)]
 l=lambda t:70*t**4-140*t**3+90*t*t-20*t+1;P=lag([l(t)*x for t,x in zip(sites,(scale,k*t,k*k*beta))]);D0=lag([scale,scale*beta,beta*t*t]);h=2*(g*s)**2*scale;phi=[C.constant(1)]
 for t in sites:phi=mul(phi,[-t,C.constant(1)])
 E=eud([a*h*h-b for a,b in zip((1,-20,90,-140,70),mul(P,D0))],phi);return P,D0,E
def det(a,b,c):return a[0]*(b[1]*c[2]-b[2]*c[1])+a[1]*(b[2]*c[0]-b[0]*c[2])+a[2]*(b[0]*c[1]-b[1]*c[0])
def inputs():
 p,d,e=loc(u,False);P,b,f=loc(v,True);q1=det(P,d,b);q3=det(P,p,d);r=[q1*x+q3*y for x,y in zip(p,b)]
 Q0=lambda X,Y:r[0]*Y*Y+r[1]*X*Y+r[2]*X*X
 sig=cut(Q0(-e[0]-f[0],e[1]+f[1])-Q0(-e[0],e[1])-Q0(-f[0],f[1]));H=cut(e[0]*f[1]-e[1]*f[0])
 t=[C.from_dict(lf.ld.literal()),C.from_dict(a0.literal()),H,sig];z=[so.pos(so.S.symmetric(x))*a for x,a in zip(t,(1,1,-1,-1))]
 assert list(map(so.digest,z))==['35789363515af471cb659fc00596baaa2c3bf914711937938f5c98f8d11bef42','c5127a9ec6b5962064176d43267d8e0b680096b2a3fc657a6e9fcdd7c3bc1f5e','26a2b1af165336d3edb23f4418c9d507e8d919e8e03aaeaf0b545cfe5fb1934f','b7598048016ccbac936ce24c745652838bb6cefa47e85bfbd2320187ee1e2a3a'];return z
