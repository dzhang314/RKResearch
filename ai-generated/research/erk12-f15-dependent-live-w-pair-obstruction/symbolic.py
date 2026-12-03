"""Denominator-safe two-by-two determinant of the two genuine scalar conditions."""
from sympy import Rational as Q, factor, symbols
A,B,S=symbols("A B S")
def eq(a,b=0):
    assert factor(a-b)==0,(a,b)
rt=3*B-2*A
a,b,w=1-A,1-B,1-S
sig=-B*B/(A*rt)
l0=B*(b-a)/(2*S)
l1=A*rt*(a-w)/(2*B*S)
ca=A*rt/(2*B*S*(a-b)*(a-w))
cb=B/(2*S*(b-a)*(b-w))
q2=ca+cb
def jnu(t):
    return S*(ca*B+cb*A)*t/2-((ca*B+cb*A)+S*q2)*t*t/3+q2*t**3/4
def j3(t):
    return A*B*t/2-(A+B)*t*t/3+t**3/4
Ea=j3(A)+A*(A-B)*(a-w)/4
Eb=j3(B)+B*B*(A-B)*(b-w)/(4*rt)
eq(Eb+sig*Ea)
d3=S*B*(A-B)/(2*rt)
tau=-B/rt
g=d3*q2-tau
eq(sig*jnu(A)+jnu(B)+g*l0)
Ma=jnu(A)+g*l1
eq(Ea*jnu(S)-Ma*j3(S),A*(A-S)**2*(B-S)/8)
print("both true Y coefficients vanish; uncancelled live w determinant A*(A-S)^2*(B-S)/8")
print("no division by J3(w), either no-tap slope, 3S-2B, or the safe quartic pair")
