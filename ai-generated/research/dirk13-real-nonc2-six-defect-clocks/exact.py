from fractions import Fraction as F
from math import comb
def mul(a,b):
 return [sum((a[i]*b[k-i]for i in range(len(a))if 0<=k-i<len(b)),F())for k in range(len(a)+len(b)-1)]
def J(a):return [F()]+[F(x,j+1)for j,x in enumerate(a)]
h=[1,-48,540,-2400,4950,-4752,1716]
assert h[0]==1 and sum(h)==7 and [sum(F(v,j+k+1)for j,v in enumerate(h))for k in range(7)]==[F(1,7)]*7
z=[-1,12,-30,20]
assert [sum(F(v,j+k+1)for j,v in enumerate(z))for k in range(3)]==[0]*3
q=mul([-1,1],z);fac=[1,-2,1]
a=[2,-9,8];b=[3,-20,20]
assert [2*v for v in J(q)]==mul([0,1],mul(fac,a))
assert [6*v for v in J([0]+q)]==mul([0,0,1],mul(fac,b))
assert [5*x-2*y for x,y in zip(a,b)]==[4,-5,0]
assert sum(v*F(4,5)**i for i,v in enumerate(a))==F(-2,25)
print('Radau cardinal: H(0)=1/7, H(1)=1, all seven exact moments 1/49.')
print('Cubic orthogonality, both primitive factorizations, and disjoint quadratics passed over Q.')
