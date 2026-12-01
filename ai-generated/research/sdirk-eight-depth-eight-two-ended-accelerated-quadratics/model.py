"""Instantaneous cubics and degree-seven integrals over the original Z[g,u,v]."""
from flint import fmpz_mpoly_ctx
from itertools import product
from math import factorial
R=fmpz_mpoly_ctx.get(('g','u','v'));g,u,v=R.gens();nil=R.constant(0)
def head(g,u):
 # divided powers 1,Y,Y^2/2! for 2P_u.
 return [2*g**2*u**2*(u-1),-2*g*u*(2*u-1)*(u-2),2*(u-1)**2*(u-2)]
def spin(a,w,g):
 for leaf in w:
  if leaf=='I':continue
  z=[0]*(len(a)+1)
  for k,x in enumerate(a):
   if leaf=='N':z[k]-=g*x;z[k+1]+=x
   else:assert leaf=='C';z[k+1]+=(k+1)*x
  a=z
 return a
def central(word,g=g,u=u,v=v):
 a=spin(head(g,u),word,g);b=head(g,v)
 return sum(x*y*(40320//factorial(i+j+1)) for i,x in enumerate(a) for j,y in enumerate(b))
if __name__=='__main__':
 from pathlib import Path
 import hashlib
 g2=g;A=3*u-2;K=4*u-(1+2*u-u*u)*(2-u);a,b,c=head(g,u)
 assert a==2*g**2*(A*(1+u)-K) and b==2*g*(-A*(2+u)+2*K) and c==4*A-2*K
 aa=(u-1)**2*(u-2);bb=-2*u*(2*u-1)*(u-2);cc=2*u*u*(u-1)
 assert bb**2-4*aa*cc==4*u**3*(u-2)*(2*u**2-6*u+3)
 print('exact normalized quadratic, all three coefficients, and factored discriminant verified')
 def sha(p):return hashlib.sha256(repr(sorted((s,int(v)) for s,v in p.to_dict().items())).encode()).hexdigest()
 now=Path(__file__).resolve().parent;read={''.join(z):central(''.join(z)) for z in product('NCI',repeat=3)}
 for w,p in sorted(read.items()):
  assert tuple(p.degrees())[0]<=7 and tuple(p.degrees())[1:]<=(3,3)
  print(w,sha(p))
 for k in (3,4,5):
  i,j=[x for x in (0,1,2) if x!=k-3]
  def pick(l,r):
   w=list('NNN');w[i]=l;w[j]=r;return read[''.join(w)]
  D=pick('I','N');assert D==pick('N','I')
  K=D*D*pick('C','C')-D*(pick('C','N')*pick('I','C')+pick('N','C')*pick('C','I'))+pick('I','I')*pick('C','N')*pick('N','C')
  print('paid four-word eliminated residual, doubleton',k,'degrees',tuple(K.degrees()),'hash',sha(K))
