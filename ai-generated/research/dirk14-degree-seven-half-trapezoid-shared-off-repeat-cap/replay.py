#!/usr/bin/env python3
"""Exact low-primitive checks for one shared proper label and one off pair."""
from sympy import Matrix, Poly, Rational as Q, cancel, prod, symbols

x,s,q,u,r,a,b= symbols("x s q u r a b")

def eq(a,b):
    assert cancel(a-b)==0

def J(p,t):
    return sum(c*t**(i+1)/(i+1) for (i,),c in Poly(p,x).terms())

def at(p,j):
    return Poly(p,x).nth(j)

# Physical signed raw pair: source s shared, a/b are same-clock copies.
# Its aggregate scalar tap at q is not its raw vertical action.
maa,mba,mbb,mas,mbs,ws = symbols("maa mba mbb mas mbs ws")
M=Matrix([[0,0,0],[mas,maa,0],[mbs,mba,mbb]])
w=Matrix([ws,a,b])
Pi=Matrix([[0,1,1]])
e_shared=Matrix([1,0,0])
vertical=Matrix([0,1,-1])
Sigma=(Pi*M)*Matrix.diag(*w)
eq(Sigma[0],ws*(Pi*M*e_shared)[0])
eq(Sigma[1]+Sigma[2],a*(Pi*M*vertical)[0]+(a+b)*mbb)
eq(Sigma[1]+Sigma[2]-(a+b)*mbb,a*(maa+mba-mbb))
eq(q/2*q**2-q**3/3,q**3/6)
print("Exact original aggregate tap, vertical pair action, and actual first trapezoid height.")

# Late return: the second singleton is already present with both donors retapped.
C=x*(x-1)*(x-r)
K=lambda p: at(p,2)+Q(3,2)*at(p,3)+Q(9,5)*at(p,4)
for i,c in ((2,1),(3,Q(3,2)),(4,Q(9,5))):
    eq((Q(1,2)-Q(1,i+1))*6,c)
eq(J(C,r),r**3*(2-r)/12)
eq(K(C),-(2*r-1)/2)
assert J(C,r).subs(r,Q(1,2))==Q(1,64)
h=r**3*(2-r)/(6*(2*r-1))
eq(J(x*C,r)+h*K(x*C),-r**3*(r-1)**3/(10*(2*r-1)))
print("Exact second separated P3/P4 hull obstruction, including the original r=1/2 polar.")

# Early return: comparison at q and the first singleton uses the same four
# numerical cardinal donors, allowing absent taps to be literally zero.
C4=x*(x-s)*(x-q)*(x-u)
L=x*(x-q)*(x-u)/(s*(s-q)*(s-u))
nodes=(0,s,q,u)
assert [cancel(L.subs(x,i)) for i in nodes]==[0,1,0,0]
def lagrange(f):
    return sum(f(y)*prod((x-v)/(y-v) for v in nodes if v != y) for y in nodes)
eq(lagrange(lambda t:t**4),x**4-C4)
eq(J(C4,u)*J(L,q)-J(C4,q)*J(L,u),
   -q**3*u**3*(q-u)**3/(120*s*(q-s)*(s-u)))
eq(J(x*(x-q)*(x-u),u),u**3*(2*q-u)/12)
eq(J(x*(x-q)*(x-u),q),q**3*(2*u-q)/12)
print("Exact early P4/shared-column determinant, and both undivided pure-shared Simpson gates.")
