"""Symbolic pure necessary next-fifth condition from actual donor cofactors."""
from sympy.polys.fields import field
from sympy import QQ,factor
from math import prod
from itertools import permutations
F,h,R,v=field('h,R,v',QQ)
q=lambda x=0,y=1:F.domain.convert(x)/F.domain.convert(y)*F.one
o,z=q(1),q(0)
m=[z,(h+q(1,2))/(h*R),o,h*R/(h+q(1,3))]
for j in (1,2):
 m.append(((q(1,j+2)+h*(1+R))*m[j+2]-h*R*m[j+1])/(q(1,j+3)+h))
M=[]
for j in (2,3,4):
 M.append([v*j*m[j-1]-(j+1)*m[j],v*j*m[j]-(j+1)*m[j+1],m[j]])
D=sum((-1)**sum(p[i]>p[j]for i in range(3)for j in range(i+1,3))*prod(M[i][p[i]]for i in range(3))for p in permutations(range(3)))
B=-72*R**3*h**4*(v-R)/((3*h+1)**3*(4*h+1)**2*(5*h+1))
assert D==B
print('exact original next determinant',factor(D.as_expr()))
# With either surviving exceptional vector, the original ν recurrence
# forces the remaining coefficients to be zero, without any h division.
F0,v0,a,b,m0=field('v,a,b,m',QQ)
z0=F0.zero
for j,mm in [(0,[z0,m0,z0,z0,z0,z0]),(-1,[z0,z0,z0,z0,z0,m0])]:
    n=[z0,z0]+[-k*(a*mm[k-1]+b*mm[k])for k in range(2,6)]
    eq=[n[k+1]-v0*n[k]-mm[k]for k in (2,3,4)]
    if j==0:assert eq==[2*v0*a*m0,z0,z0]
    else:assert eq==[z0,z0,-5*b*m0]
print("exceptional eta=0 leaves only ν2; recurrence j=2 forces it zero")
print("exceptional eta=-1/5 leaves only ν5; recurrence j=4 forces it zero")
