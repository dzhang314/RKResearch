"""Exact rational illustration of the scalar deleted-root identity only."""
from fractions import Fraction as F
from math import prod

def hull(nodes):
    p=[F(1)]
    for x in nodes:
        p=[(p[i-1] if i else 0)-x*(p[i] if i<len(p) else 0)
           for i in range(len(p)+1)]
    return p

def integral(p):
    return sum(v/F(i+1) for i,v in enumerate(p))

x0=[F(0),F(1),F(-1,5),F(1,27),F(1,13),F(2,17),F(3,19),F(7,23),
    F(1,3),F(4,11),F(5,12),F(11,19),F(7,10),F(16,17)]
g=F(5,6)
assert len(set(x0))==14 and g not in x0
all_sites=x0+[g]
tau=-integral(hull(x0))
assert tau != 0
def cof(nodes,i):
    return integral(hull(nodes[:i]+nodes[i+1:]))
def nodal_derivative(nodes,i):
    return prod(nodes[i]-y for j,y in enumerate(nodes) if i!=j)
last=cof(all_sites,14)+tau
assert last==0
w0=[cof(x0,i)/nodal_derivative(x0,i) for i in range(14)]
w1=[(cof(all_sites,i)+tau)/nodal_derivative(all_sites,i) for i in range(15)]
assert w1==w0+[0]
assert all(v!=0 for v in w0)
assert [sum(w*x**k for w,x in zip(w1,all_sites)) for k in range(14)]==[F(1,k+1) for k in range(14)]
assert sum(w*x**14 for w,x in zip(w1,all_sites))-F(1,15)==tau
print("Rational padding with exactly zero extra mass preserves all fourteen required quadrature moments.")
print("The degree-fourteen moment has the predicted common-numerator shift.")
