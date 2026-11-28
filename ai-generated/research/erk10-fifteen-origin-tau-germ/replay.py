#!/usr/bin/env python3
"""Boundary head roots forced by the two actual symmetric equations."""
import sympy as S
c,R,E,l0,l1,l2,t,om=S.symbols("c R E l0 l1 l2 tau omega")
# At tau=0: E_1 = R E_0, from the first outer moment relation.
E1=R*E
x=R*c**2*E
y=E*(-R*c-c**2)+c*E1
z=-R*c**2*E1
D=x*l0+y*l1
assert S.expand(D+c**2*E*(l1-R*l0))==0
s=(y*l2-z*l0)/D
p=(-z*l1-x*l2)/D
r=(l2-R*l1)/(l1-R*l0)
assert S.cancel(s-R-r)==0
assert S.cancel(p-R*r)==0
assert S.cancel(s*s-4*p-(R-r)**2)==0
print("boundary pivot -c² E₀ (l₁−R l₀), head roots R and (l₂−R l₁)/(l₁−R l₀)")
print("boundary head discriminant is the literal square of their gap")
print("inner discriminant specialization",((c-om*t)**2-4*t).subs(t,0))
