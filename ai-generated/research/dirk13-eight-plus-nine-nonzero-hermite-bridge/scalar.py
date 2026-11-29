from fractions import Fraction as F
from itertools import combinations
from math import prod,isqrt
def poly(nodes):
 p=[1]
 for t in nodes:p=[(p[k-1]if k else 0)-(t*p[k]if k<len(p)else 0)for k in range(len(p)+1)]
 return p
def mom(ns,h=0):return sum((a/F(j+h+1)for j,a in enumerate(poly(ns))),F(0))
def calc(ns):
 m=mom(ns)
 if not m:return
 l=mom(ns,1)/m
 if l in ns or not 0<l<1:return
 lds=ns+[l];x=lds[4:]+[F(1)];weights=[mom(lds[:i]+lds[i+1:])/prod(z-v for j,v in enumerate(lds)if i!=j)for i,z in enumerate(lds)]
 if not all(weights):return
 w=[*weights[4:],weights[3]]
 der=[prod(xx-xj for j,xj in enumerate(x)if j!=i)for i,xx in enumerate(x)]
 mm=[sum(xx**j/(v*d*d)for xx,v,d in zip(x,w,der))for j in range(3)];D=mm[1]**2-mm[0]*mm[2]
 if D<=0 or not mm[0]:return
 assert all(sum(ww*xx**j for ww,xx in zip(weights,lds))==F(1,j+1)for j in range(13))
 print('sites',list(map(str,lds)),'new terminal last',list(map(str,x)));print('weights',list(map(str,weights)));print('M00,M01,M11',*mm,'positive discriminant',D,'B unit-scale ratio',ns[2]/ns[1]);return x,w,der,mm,D
if __name__=='__main__':
 for den in [12,14,15,16,18]:
  aa,bb=F(1,3),F(2,3);choices=[F(k,den)for k in range(1,den)if F(k,den)not in (aa,bb)]
  for ss in combinations(choices,7):
   ans=calc([F(0),aa,bb,F(1),*ss])
   if ans:quit()
