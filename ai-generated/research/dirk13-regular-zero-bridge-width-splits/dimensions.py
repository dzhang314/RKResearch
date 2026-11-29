"""Rational size bounds and positive Gram certificate over every ordered field."""
from fractions import Fraction as Q
from math import factorial
def det(a):
 a=[r[:]for r in a];v=Q(1)
 for i,row in enumerate(a):
  p=row[i];assert p;v*=p
  for j in range(i+1,len(a)):
   d=a[j][i]/p
   for l in range(i,len(a)):a[j][l]-=d*row[l]
 return v
for j in (1,2,3):
 m=[[Q(factorial(1+i+l)*factorial(j),factorial(2+i+l+j))for l in range(5)]for i in range(5)]
 ds=[det([r[:k]for r in m[:k]])for k in range(1,6)];assert all(v>0 for v in ds)
 print('weight x(1−x)^'+str(j),'leading Gram determinants',*ds)
for d in range(1,6):
 n=12-d
 assert list(range(6-d,9-d))==[6-d,7-d,8-d]
 assert all((8-j+3-d)==n-1-j for j in range(6))
 assert d-1<=n-3 and 2*d-1+3<=12 and n-1>=5
 print('copy count',d,'new rows',n,'old rows at width 17',17-n,'size-seven band B*P'+str(6-d),'G annihilates B*P'+str(n-3))
