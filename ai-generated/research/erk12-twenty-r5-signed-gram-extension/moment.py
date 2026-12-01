"""Exact moment determinant and pivots for the sign-independent complement."""
from fractions import Fraction as Q
from math import prod
H=[[Q(1,(i+j+3)*(i+j+4))for j in range(5)]for i in range(5)]
pivots=[]
for i in range(5):
    p=H[i][i];pivots.append(p)
    for j in range(i+1,5):
        c=H[j][i]/p
        H[j]=[u-c*v for u,v in zip(H[j],H[i],strict=True)]
d=prod(pivots)
assert pivots==[Q(1,12),Q(1,300),Q(1,5880),Q(1,105840),Q(1,1829520)]
assert d==Q(1,2**15*3**9*5**5*7**5*11**2)==Q(1,4098895247462400000)
print('exact diagonal pivots:',*[str(p)for p in pivots])
print('exact moment determinant:',d)
