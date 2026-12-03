"""Exact shifted Legendre energy and degree-six orthogonality."""
from fractions import Fraction as Q
from math import comb
from sys import argv
assert argv[1:] in ([],["direct"])
def diff(c):return [i*c[i] for i in range(1,len(c))]
def mul(a,b):
    C=[Q(0)]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):C[i+j]+=u*v
    return C
def add(a,b):
    n=max(len(a),len(b))
    return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(n)]
def scale(a,c):return [c*v for v in a]
def ip(c):return [Q(0)]+[Q(v)/(i+1) for i,v in enumerate(c)]
if not argv[1:]:
    L=[(-1)**(7-k)*comb(7,k)*comb(7+k,k) for k in range(8)]
else:
    # Shifted Rodrigues: D^7[x^7(x-1)^7]/7! in coefficients.
    c=[0]*7+[(-1)**(7-k)*comb(7,k) for k in range(8)]
    for i in range(7):c=diff(c)
    L=[Q(v)/5040 for v in c]
assert L==[-1,56,-756,4200,-11550,16632,-12012,3432]
Lp=diff(L)
a=[0,1,-1]
assert diff(mul(a,Lp))==scale(L,-56)
E=add(mul(L,L),scale(mul(a,mul(Lp,Lp)),Q(1,56)))
assert diff(E)==scale(mul([-1,2],mul(Lp,Lp)),Q(1,56))
for j in range(7):assert sum(ip([0]*j+L))==0
assert E[0]==sum(E)==1
print("Exact shifted Legendre degree-seven energy and seven moment identities verified.")
