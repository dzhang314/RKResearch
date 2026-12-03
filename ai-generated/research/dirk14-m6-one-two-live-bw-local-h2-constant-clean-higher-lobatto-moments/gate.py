"""Exact fixed Lobatto error and degree-seven/eight cardinal coefficients."""
from fractions import Fraction as Q
from math import comb
from sys import argv
assert argv[1:] in ([],["direct"])
D=[1,-27,225,-825,1485,-1287,429]
def mul(a,b):
    c=[Q(0)]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):c[i+j]+=u*v
    return c
def add(a,b):
    return [ (a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))]
def ip(a):return [0]+[Q(x)/(i+1) for i,x in enumerate(a)]
def yd(n):return [(-1)**i*comb(n,i) for i in range(n+1)]
if not argv[1:]:
    kap=sum(ip(mul([0,1,-1],mul(D,D))))/429**2
else:
    kap=sum((Q(a*b,(i+j+2)*(i+j+3)) for i,a in enumerate(D) for j,b in enumerate(D)))/429**2
assert kap==Q(1,154594440)
num=0
for t in (Q(1,11),Q(2,7),Q(5,6),Q(1,2)):
    for L in (Q(3),Q(-11,5)):
        M=L*(t-3)
        P=[Q(2),Q(3),Q(5),Q(-3),Q(11),M,L]
        if not argv[1:]:
            W7=add(mul(yd(7),ip(P)),[-x/8 for x in mul(yd(8),P)])
            W8=add(mul(yd(8),ip(P)),[-x/9 for x in mul(yd(9),P)])
            d7=kap*W7[14]
            d8=kap*(W8[14]+Q(15,2)*W8[15])
        else:
            # Weighted pair of coefficient evaluations at the exact two top degrees.
            g=lambda n,m: sum(ip(P)[i]*(-1)**(m-i)*comb(n,m-i) for i in range(1,8) if 0<=m-i<=n)-sum(Q(P[i],n+1)*(-1)**(m-i)*comb(n+1,m-i) for i in range(7) if 0<=m-i<=n+1)
            d7=kap*g(7,14);d8=kap*(g(8,14)+Q(15,2)*g(8,15))
        assert d7==-Q(15,56)*kap*L
        assert d8==(4-Q(28,27)*t)*d7
        num+=1
print("Exact degree-fourteen Lobatto error",kap)
print("Degree-seven/eight primitive delta coefficient checks:",num)
