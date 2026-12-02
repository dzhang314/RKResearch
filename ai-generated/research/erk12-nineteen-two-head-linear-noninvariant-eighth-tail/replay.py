"""Exact scalar gate for a three-consecutive unshadowed detector tail."""
import sympy as S
P,t,R=S.symbols("P t R")
d,e=t-1,P-1
D=R-1
B=R/t-1
h=((2*P*B-3*D)*(R*d+D*e)
   +D*(4*(R/t)*d*(t-S.Rational(1,2))-2*B*e*e))
C0=R*R*t+2*R*t*t-6*R*t+2*R+t
N=t*(R-1)*(R*t-1)
assert S.cancel(h-(N-P*C0)/t)==0
special=1/(3-2*t)
assert S.cancel(C0.subs(R,special)-6*(t-1)**2/(3-2*t)**2)==0
assert S.cancel(N.subs(R,special)/C0.subs(R,special)-t)==0
print("three consecutive actual detectors force the forbidden middle-clock repeat")
