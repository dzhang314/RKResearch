"""Stdlib control in actual coordinates: compute all eight literal cardinal polynomials independently of the symmetric Schur complement."""
from math import comb,factorial
from fractions import Fraction as F
from itertools import product
from codec import load
def run(p,q,printed=True):
 extra,_,_=load()
 if p==151:U=[33,120];X=[60,95];c=72;B,D,E=35,133,150;branches=[(5,[(99,75),(114,15)]),(100,[(53,129),(98,18)])]
 else:
  assert p==383;U=[76,309];X=[185,202];c=68;B,D,E=122,302,61;branches=[(201,[(29,209),(364,226)]),(284,[(27,53),(70,139)])]
 inv=lambda a:pow(a%p,-1,p)
 def val(f):
  return sum(x.numerator*inv(x.denominator)*pow(q,j,p)*pow(2,i,p)for i,row in enumerate(f)for j,x in enumerate(map(F,row)))%p
 def rat(r):return val(r[0])*inv(val(r[1]))%p
 def vl(z,t):return(rat(z[0])+t*rat(z[1]))%p
 def det(a):
  m=[list(x)for x in a];z=1
  for j in range(len(a)):
   r=next((i for i in range(j,len(a))if m[i][j]%p),None)
   if r is None:return 0
   if r!=j:m[r],m[j]=m[j],m[r];z=-z
   vv=inv(m[j][j]);z=z*m[j][j]%p
   for i in range(j+1,len(a)):
    u=m[i][j]*vv;m[i]=[(x-u*y)%p for x,y in zip(m[i],m[j])]
  return z
 def cr(a,b,iv):return [det([[b[k]if i==j else x for i,x in enumerate(row)]for k,row in enumerate(a)])*iv%p for j in range(len(a))]
 def mu(n,i):
  return sum(comb(n,j)*comb(i,k)*(-1)**(n+i-j-k)*factorial(k)*inv(factorial(j+k+1))*pow(7*q+2,j+k,p)for j in range(n+1)for k in range(i+1))%p
 phi=[(0,0),(1,0),(2,0),(0,1)];modes=[(i,0)for i in range(5)]+[(i,1)for i in range(3)]
 def phi0(g,m):return [pow(g[0],i,p)*pow(g[1],j,p)%p for i,j in m]
 ans=[]
 for t,R in branches:
  tr=[[vl(z,t)for z in row]for row in extra['t5']]
  ds=[]
  for i,j,k in product((1,-1),repeat=3):
   pairs=[(0,1),*[(h,B)for h in U[::i]],*[(h,D)for h in X[::j]],(c,E),*R[::k]]
   m=[phi0(v,modes)for v in pairs];dm=det(m);assert dm;ds.append(dm);iv=inv(dm)
   for n in range(8):
    card=cr(m,[int(h==n)for h in range(8)],iv);actual=[sum(z*mu(2,i+k) for z,(i,j)in zip(card,modes)if not j+l)%p for k,l in phi]
    if n in (0,5):expected=tr[n]
    else:
     t0=1 if n in (1,2)else 3 if n in(3,4)else 6
     h=pairs[n][0];s=(pairs[t0][0]+pairs[t0+1][0])%p;expected=[(y-(s-h)*x)*inv(2*h-s)%p for x,y in zip(tr[t0],tr[t0+1])]
    assert actual==expected
  assert set(ds)=={ds[0],(-ds[0])%p}
  ans.append(ds[0])
 if printed:print('literal w=2',p,q,'two directions',list(zip([r[0]for r in branches],ans)),'nonzero 8x8 determinants; all 8 within-height orderings x 8 cardinals x 4 modes per direction')
 return ans
if __name__=='__main__':run(151,24);run(383,278)
