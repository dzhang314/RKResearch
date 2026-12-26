"""Exact polynomial identities and stable damped-rotation counterexamples."""
import json,importlib.util
from fractions import Fraction as F
from math import factorial
from pathlib import Path
B=Path(__file__).parent
spec=importlib.util.spec_from_file_location('coverage',B/'two-clock-envelope-check.py')
m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
A=json.loads((B.parent/'erk-accuracy-embedded-adaptive'/'tableaux.json').read_text())
def get(name):
 t=A[name];a=[list(map(F,r)) for r in t['A']]
 R=m.poly(a,list(map(F,t['b'])));L=m.poly(a,list(map(F,t['low'])))
 R[0]=L[0]=F(1)
 return R,L,[r-l for r,l in zip(R,L)]
R,L,D=get('DVERK 65')
assert R==[F(1,factorial(k)) for k in range(7)]+[F(1,5400),0]
assert D==[0]*6+[-F(1,2160),F(1,5400),0]
assert F(5400,factorial(6))==F(15,2)<=2*6-1
def check(name,x,y,rmax,lmax,dmax,emin):
 R,L,D=get(name)
 def val(p):
  a=b=F(0)
  for c in reversed(p):a,b=x*a-y*b+c,y*a+x*b
  return a,b
 def sq(v):return sum(u*u for u in v)
 r,l,d=map(val,(R,L,D))
 e=val([F(1,factorial(k)) for k in range(31)])
 assert x<0 and x*x+y*y<16
 eps=F(4**31,factorial(31))
 assert sq(r)<rmax*rmax and sq(l)<lmax*lmax
 assert sq(d)<dmax*dmax
 assert sq(tuple(a-b for a,b in zip(r,e)))>(emin+eps)**2
 return dict(pair=name,real=str(x),imag=str(y),primary_upper=str(rmax),companion_upper=str(lmax),
             difference_upper=str(dmax),true_error_lower=str(emin))
if __name__=='__main__':
 print('DVERK identities exact; convexity coefficient condition verified.')
 print(check('Fehlberg 54',-F(1,10),F(3),F(763,1000),F(992,1000),F(479,1000),F(631,1000)))
 print(check('Verner 87',-F(3,2),F(13,5),F(225,1000),F(225,1000),F(651,10**6),F(1411,10**6)))
