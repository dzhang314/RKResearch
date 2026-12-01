from flint import fmpq_mpoly_ctx,fmpq as Q
from functools import lru_cache
from itertools import combinations,product
from pathlib import Path
from math import prod
import json,time
R=fmpq_mpoly_ctx.get(('X','g','s','y','u','v'));X,g,s,y,u,v=R.gens();one=R.constant(1);zero=one-1;ju=u**3-9*u*u+18*u-6;jv=v*v-Q(1,2);can=lambda a:(a%jv)%ju
def co(f,i,n):return R.from_dict({tuple(0 if j==i else k for j,k in enumerate(t)):a for t,a in f.to_dict().items() if t[i]==n})
def sub(f,i,z):return can(sum((co(f,i,j)*z**j for j in range(f.degrees()[i]+1)),zero))
def conj(f):return R.from_dict({t:(-a if t[-1] else a) for t,a in f.to_dict().items()})
def cof(f):
 f=can(f);bc=conj(f);z=can(bc*f);assert z.degrees()[5]==0;cols=[]
 for j in range(3):t=can(z*u**j);cols.append([co(t,4,i) for i in range(3)])
 a,b,c=cols;s0=b[1]*c[2]-b[2]*c[1];s1=c[1]*a[2]-c[2]*a[1];s2=a[1]*b[2]-a[2]*b[1];be=can(bc*(s0+s1*u+s2*u*u));norm=can(be*f);assert norm.degrees()[4:]==(0,0);return be,norm
def div(a,b):
 a,b=can(a),can(b);q=a
 if b.degrees()[4] or b.degrees()[5]:
  adj,n=cof(b);q=can(a*adj);b0=n
 else:b0=b
 q,r=divmod(q,b0);assert not r and can(q*b)==a;return q
def mondiv(f,h,i):
 f=can(f);h=can(h);n=h.degrees()[i];assert co(h,i,n)==one;z=R.gens()[i];qq=zero
 while f and (m:=f.degrees()[i])>=n:
  t=co(f,i,m)*z**(m-n);qq+=t;f=can(f-t*h)
 assert not f;return qq
def det(rows):
 n=len(rows);acc={0:one}
 for i in range(n):
  nxt={}
  for h,val in acc.items():
   for j,a in enumerate(rows[i]):
    if h>>j&1 or not a:continue
    sg=-1 if (h>>(j+1)).bit_count()%2 else 1;k=h|1<<j;nxt[k]=nxt.get(k,zero)+sg*can(val*a)
  acc={k:can(z) for k,z in nxt.items()}
 return acc[(1<<n)-1]
def resultant(f,h,i):
 m,n=f.degrees()[i],h.degrees()[i];fc=[co(f,i,k) for k in range(m,-1,-1)];hc=[co(h,i,k) for k in range(n,-1,-1)];rows=[[zero]*j+fc+[zero]*(n-1-j) for j in range(n)]+[[zero]*j+hc+[zero]*(m-1-j) for j in range(m)];return det(rows)
def qres(f,h,i):
 n=h.degrees()[i];a,b,c=co(f,i,2),co(f,i,1),co(f,i,0);assert n>=1 and a and f.degrees()[i]==2
 U,V,D=co(h,i,n-1),co(h,i,n),one
 for j in reversed(range(n-1)):D=can(a*D);U,V=can(D*co(h,i,j)-c*V),can(a*U-b*V)
 raw=can(a*U*U-b*U*V+c*V*V)
 # Divide by one copy of the original quadratic leading coefficient at a time.
 adj,norm=cof(a)
 for _ in range(n-1):
  q,r=divmod(can(raw*adj),norm);assert not r and can(q*a)==raw;raw=q
 return raw
def quotient(f,b):
 bc,n=cof(b);q,r=divmod(can(f*bc),n)
 if r:return None
 assert can(q*b)==f;return q
@lru_cache(None)
def build(st):
 A=2+2*v;B=2-2*v if st else 3+4*v;m=zero if st else (1+6*v)/2;a=(A-1)/2;b=(B-1-m)/2;xx=1-g;be=1-g*u;sig=2*(xx-g);la0=g*A;lb0=g*B;L=lambda t:can((1+t*(-20+t*(90+t*(-140+70*t))))/70)
 l1=lambda t:t-Q(1,2);l2=lambda t:can(t*t-t+Q(1,6));l3=lambda t:can(t**3-Q(3,2)*t*t+Q(3,5)*t-Q(1,20));K=lambda t:can(1+12*l1(t)*l1(be)+180*l2(t)*l2(be)+2800*l3(t)*l3(be))
 la,lb,ka,kb=L(la0),L(lb0),K(la0),K(lb0);cl=can(a*kb-b*ka);ck=can(b*la-a*lb);D=can(la*kb-lb*ka);C=lambda t:can(cl*L(t)+ck*K(t));CX=C(X);Q5=lambda t:can((t-be)*L(t))
 H4=div(-(s**3/3-s*s-(A+B)*(s*s/2-s)+A*B*(s-1)),-4*one/3+2*(A+B)-2*A*B);gaps=can((s-A)*(s-B));E4=div(mondiv(C(g*s)-can(D*H4),gaps,2),g)
 R2=lambda t:can(g*g*(t-xx)*(cl*(t+xx+sig)+co(CX,0,3))-C(xx));sites=[la0,lb0,xx];vals=[div(Q5(la0)*R2(la0),a),div(Q5(lb0)*R2(lb0),b),can(-D*Q5(xx))];G=can(prod((X-t for t in sites),start=one));vm=can((lb0-la0)*(xx-la0)*(xx-lb0));den=can(D*vm)
 Hb=can(den*g*g*G)
 for i,t in enumerate(sites):
  z0,z1=sites[:i]+sites[i+1:];Hb+=(-1)**(2-i)*can(vals[i]*(z1-z0)*(X-z0)*(X-z1))
 Hb=can(Hb);BB=mondiv(den*R2(X)*Q5(X)-CX*Hb,G,0);assert BB.degrees()[0]==3
 guards=[('g',g),('head',div(D,g)),('leading C',cl),('correction',ck),('Gaussian',L(be)),('continued mark',div(C(be),g) if quotient(C(be),g) is not None else C(be)),('A=x',can(xx-la0)),('B=x',can(xx-lb0)),('A=mark',can(be-la0)),('B=mark',can(be-lb0))]
 for name,z in guards:
  n=0
  while (h:=quotient(BB,z)) is not None:BB=h;n+=1
  assert n==int(name in ('correction','A=x','B=x'));
  if n:print('original missing cubic scalar',st,name,n,BB.degrees(),flush=True)
 ss=sub(BB,0,g*s);rd=qres(E4,ss,2);print('actual marked seventh/star-rear fourth projection',st,E4.degrees(),BB.degrees(),rd.degrees(),flush=True)
 for name,z in guards:
  n=0
  while (h:=quotient(rd,z)) is not None:rd=h;n+=1
  assert n=={'g':3,'head':2,'leading C':1,'Gaussian':int(st)}.get(name,0);
  if n:print('original marked seventh fourth projection cut',st,name,n,rd.degrees(),flush=True)
 assert rd.degrees()[1]==(34 if st else 38);return E4,BB,rd,cl,ck,D
if __name__=='__main__':
 for st in (True,False):build(st)
