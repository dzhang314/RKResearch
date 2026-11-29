"""Exact two-hull eliminant and two independent algebraic Lobatto checks."""
from itertools import combinations
from math import factorial
import sympy as s
u,x,y,t,z,w=s.symbols("u x y t z w")
lob=lambda z:42*z**4-84*z**3+56*z**2-14*z+1
gate=lambda x,y,t:t*(x**2-4*x*y+y**2)+x*y*(x+y)
h=s.Poly((z-x)*(z-y)*(z-t),z)
m=[factorial(j+1)*t**j*s.prod(i-u for i in range(j+2,6)) for j in range(5)]
a,b=[s.factor(sum(h.nth(i)*m[i+k] for i in range(4))) for k in range(2)]
f=x*y*u**2+(2*t*(x+y)-7*x*y)*u+6*t**2-8*t*(x+y)+12*x*y
d=t*(x+y)-2*x*y
e=6*t**2-7*t*(x+y)+8*x*y
assert s.expand(a+u*t*(u-5)*f)==0
assert s.expand(b-2*u*t**2*(f+d*u+e))==0
assert s.expand(d*d*f-(x*y*d*u+(2*t*(x+y)-7*x*y)*d-x*y*e)*(d*u+e)
                +6*t*(x-t)*(y-t)*gate(x,y,t))==0
print("cubic hulls and the division-free eliminant: exact")
# t and the omitted fourth root w determine the unordered pair x,y
# through x+y=2-t-w and xy=1/(42*t*w).
T=42*t*t*w*(2-t-w)**2+2-7*t-w
D=s.cancel((lob(w)-lob(t))/(w-t))
h=s.rem(s.resultant(D,T,w),lob(t),t)
assert s.expand(h-24696*(8*t-7)*(22*t**2-16*t+1))==0
N=s.resultant(lob(t),h,t)
assert N==67243024394034260115456
print("exact two-root resultant:",N)
p=37
rr=[v for v in range(p) if lob(v)%p==0]
assert rr==[6,8,30,32]
g=[gate(x,y,t)%p for t in rr for x,y in combinations([a for a in rr if a!=t],2)]
assert g==[5,5,35,31,12,14,21,35,24,22,35,35]
print("split prime roots:",rr,"; all 12 residues:",g)
