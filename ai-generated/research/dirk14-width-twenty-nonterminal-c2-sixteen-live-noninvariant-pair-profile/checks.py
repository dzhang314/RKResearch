from itertools import product
from fractions import Fraction as Q
from math import prod
from sys import argv
import sympy as S
mode=argv[1]
assert mode in ('standard','direct')
xs=list(map(Q,range(16)))
mu=[1/prod(i-j for j in xs if j!=i) for i in xs]
assert all(sum(a*i**k for a,i in zip(mu,xs))==int(k==15) for k in range(16))
shapes=[(h,d) for h,d in product(range(8),range(4)) if max(h,4+d)==7]
assert len(shapes)==11
for h,d in shapes:
    for j in range(7,12):
        ell=min(j-h,j-4-d)
        assert ell==j-7
        assert (j+1)+(j-3)-ell==j+5
        assert (j+1)+(j-3)-(ell+1)==j+4
    assert max(2*h+1,d+12)<=15
    if d<=2:
        assert h==7 and max(2*h,d+12)<=14
print('Sixteen pooled labels: degree 15 barycentric leading rule; raw ranks j+5 versus pooled polynomial ranks j+4.')
a,b,x,y=S.symbols('a b x y')
P=(a*x+b*y)**2-(a+b)*(a*x*x+b*y*y)
if mode=='standard':
    assert S.expand(P+a*b*(x-y)**2)==0
else:
    assert S.factor(P)==-a*b*(x-y)**2
assert S.expand(P.subs(b,-a)-a*a*(x-y)**2)==0
print('Physical pair variance identity holds identically, including a+b=0; no division by pooled defect.')
# Reproducing-kernel coefficient Gram on P6 for the x weight.
G=S.Matrix([[S.Rational(1,i+j+2) for i in range(7)] for j in range(7)])
assert G.det()>0
z=S.symbols('z')
rhs=S.Matrix([z**i for i in range(7)])
coeff=G.inv()*rhs
assert all(S.expand(v)==0 for v in G*coeff-rhs)
print('Weighted scalar profile kernel: exact 7-by-7 Gram reproduces every degree <=6 monomial.')
