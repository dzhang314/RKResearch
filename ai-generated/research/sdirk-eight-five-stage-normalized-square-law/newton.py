"""A triangular interpolation formula for the physical fifth-row action; the
last abscissa need not differ from the first three abscissae."""
from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO
from math import prod
import sys,os
R=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
sys.path.insert(0,str(R/'sdirk-eight-single-vertical-fifth-site-native'))
from factor import m
def check(u,p):
 rows=[];old=m.cramer
 def intercept(M,B):
  r=old(M,B);rows.append(r);return r
 m.cramer=intercept
 try:
  with redirect_stdout(StringIO()):v,a,x,_=m.phase(u,p)
 finally:m.cramer=old
 F=m.Fr;D=m.D
 def eq(z,y):
  z,y=map(F,(z,y));assert z.d.gcd(D)==y.d.gcd(D)==1 and (z.n*y.d-z.d*y.n)%D==0
 g=F([0,1]);t=g*v;beta=1+2*v-v*v;k=4*v-beta*(2-v);s=3*v-2;adj=m.solve(k,2*t*s)
 c=[g,g+t,g+2*t,a,x];h=[z-g for z in c];Q=[[],[t],[2*t-adj,adj],rows[0][1],rows[1][1]]
 nz=lambda z: z.n.gcd(D)==z.d.gcd(D)==1
 def N(y):return [sum((s*z for s,z in zip(row,y)),F(0))for row in Q]
 zero=F(0);one=[F(1)]*5;H=m.grade(g,v,c,Q)[-1]
 assert all(not H[i].n for i in (0,1,2)) and nz(H[3])
 uval=N(h)[4];vval=N([k*k for k in h])[4];y3=N(N(h))[4];eq(y3,2*vval-h[4]*uval)
 m3=m.solve(H[3],2*s*(vval-t*uval)-2*k*y3);eq(m3,Q[4][3])
 def applied(w):
  a0=w[0];a1=m.solve(t,w[1]-w[0]);a2=m.solve(2*t*t,w[2]-2*w[1]+w[0])
  chi=w[3]-a0-a1*h[3]-a2*h[3]*(h[3]-t)
  return a0*h[4]+a1*uval+a2*(vval-t*uval)+chi*m3
 for j in range(4):
  bas=[F(int(i==j))for i in range(5)]
  eq(applied(bas),Q[4][j])
 # The actual two-row expressions use the opposite sign for regular mark.
 m.earlier.S=F;T=m.earlier.literal_pencil(g,F(u),v,a)[2];r=T[1][0];w=T[0][0]
 yy=h[4];dd=x-a;AU=2*((1+beta)*yy-beta*g);AV=-3*beta
 BU=r*(k*yy-s*t)+w*k*dd;BV=r*(s-2*k);det=AU*BV-AV*BU;assert nz(det)
 E=beta*g*g*yy-yy*(g*g+2*g*yy-yy*yy);J=w*dd*s*(yy-t)*yy
 eq(uval,m.solve(det,E*BV-AV*J));eq(vval,m.solve(det,AU*J-BU*E))
 print('phase',u,'prime',p,'full-fibre Newton basis {1,h,h(h-t),H}, Cramer moments and all four archived row entries agree')
if __name__=='__main__':
 for p in (1009,1013,1033):
  for u in (1,2):check(u,p)
