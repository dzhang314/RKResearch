"""Two genuine augmented covectors, exact support, and the original earlier Ld test."""
from fractions import Fraction as Q
from itertools import product
from sympy import QQ, Matrix, Poly, symbols
from sympy.polys.fields import field

A,B,C,u,w,e=symbols('A B C u w e')
D=Poly(Matrix([[A+e*u,B],[-C*w,C-u]]).det(),u)
assert D.degree()==2 and D.LC()==-e
rows=set()
for b,c in product([False,True],repeat=2):
    for g in product([False,True],repeat=4):
        if not any(g):continue
        pairs=list(zip(g[:-1],g[1:]))
        if b and any(not a and v for a,v in pairs):continue
        if not b and sum(g[:-1])>1:continue
        if c and any(a and not v for a,v in pairs):continue
        if not c and any(g[1:]):continue
        if b and c and sum(a or v for a,v in pairs)>D.degree():continue
        rows.add(tuple(i+1 for i,a in enumerate(g)if a))
assert rows=={(1,),(4,),(3,4)}
assert Q(1,3)/(Q(1,3)-Q(1,4))==4
print('Actual augmented moment determinant degree two; only inverse-square, inverse, or linear-over-Y support')

F,s,t,w=field('s t w',QQ)
o=F(1)
r=1+s+t-3*w
d=-s*(1-r)/(2*(s-r))
gt=s*(t-r)/(t*(s-r))
alpha=s*s/2+d
f=-alpha*(t-1)/(2*(s-1))
e=2*d/3+(alpha-s**3/3-2*d/3)*(t-1)/(s-1)
B=(d/s+o/2)/(s-1);A=-o/2-B
assert A+B==-o/2 and A*s+B*s*s==d
res=gt*(A*t*t/2+B*t**3/3)-(f-A*d-B*e)
assert res==-s*(s-t)*(t-1)*(t-w)/(4*(1+t-3*w)**2)
print('Original earlier Ld equation in the last live branch has exact nonzero t−w collision factor')
