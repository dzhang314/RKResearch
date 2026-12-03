#!/usr/bin/env python3
"""Exact comparisons in the original three-layer Ad=0 exit."""
from sympy import Rational, cancel, diff, symbols

X,a,b,c,k=symbols("X a b c k")
D=a*X**2+b*X+c
R=D+X**2/2
J=X**2*(X-1)*(a*X/4-c/2)
assert cancel((diff(J,X)-X*D).subs(b,-3*a/4-3*c/2))==0
H=X*(a*X/4-c/2)-k*D
s0={b:-3*a,c:3*a/2}
ratio0=cancel(H.subs(s0).subs(X,0)/R.subs(s0).subs(X,0))
ratio1=cancel(diff(H.subs(s0),X).subs(X,0)/diff(R.subs(s0),X).subs(X,0))
assert ratio0==-k and ratio1==Rational(1,4)-k
s1={b:-3*(a+1)/2,c:(a+2)/2}
w=(a+2)/(2*a+1)
sigma=(a+1)/(2*a)
assert cancel(R.subs(s1).subs(X,w))==0
assert cancel(H.subs(s1).subs(k,(a+1)/2).subs(X,w))==0
assert cancel(H.subs(s1).subs(k,(a+1)/2).subs(X,sigma)
              +(a-1)*(a+1)/(16*a))==0
assert sigma.subs(a,-1)==0
assert w.subs(a,1)==sigma.subs(a,1)==1
print("three-layer Ad=0: both literal clean6 repeat branches fail exactly")
