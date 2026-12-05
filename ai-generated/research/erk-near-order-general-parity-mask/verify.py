from fractions import Fraction as Q
from math import factorial
for p in range(7,21):
    q=(p-5)//2
    assert q>=1 and 2*q+4<=p-1<2*(q+1)+4
    print(p,"mask exponent",Q(1,q))
for r in range(2,18):
    u=Q((r+1)**2,(r+2)*(r+3));v=Q(r+1,r+3)
    L=Q(1,r+3)-(u+v+1)/(r+2)+(u*v+u+v)/(r+1)-u*v/r
    assert L==Q(-2*(r+1),r*(r+2)**2*(r+3)**2)<0
def beta(n,m):return Q(factorial(n)*factorial(m),factorial(n+m+1))
mom=[beta(j+2,2)/beta(2,2)for j in range(4)]
assert mom==[1,Q(1,2),Q(2,7),Q(5,28)]
# S=a+b,P=ab; normalized integral q and t*q at p8:
S=Q(1);P=Q(3,14)
assert mom[2]-S*mom[1]+P==0
assert mom[3]-S*mom[2]+P*mom[1]==0
print("Exact one-head and pair-mask constants pass.")
