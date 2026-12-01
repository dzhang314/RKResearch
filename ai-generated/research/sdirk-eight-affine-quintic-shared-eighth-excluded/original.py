from flint import fmpq_mpoly_ctx,fmpq as Q
from functools import lru_cache
from itertools import combinations,product
from pathlib import Path
from math import prod
import json,time
R=fmpq_mpoly_ctx.get(('X','g','s','y','u','v'));X,g,s,y,u,v=R.gens();one=R.constant(1);zero=one-1;ju=u**3-3*u*u+Q(3,4)*u+Q(1,2);jv=v*v-Q(1,2);can=lambda a:(a%jv)%ju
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
@lru_cache(None)
def build(star):
 A=2+2*v;B=2-2*v if star else 3+4*v;mt=zero if star else (1+6*v)/2;a=(A-1)/2;b=(B-1-mt)/2;xx=1-g;c=xx-g*u;be=xx-2*g*u;L=lambda z:can((1+z*(-20+z*(90+z*(-140+70*z))))/70)
 l1=lambda z:z-Q(1,2);l2=lambda z:can(z*z-z+Q(1,6));l3=lambda z:can(z**3-Q(3,2)*z*z+Q(3,5)*z-Q(1,20));K=lambda z:can(1+12*l1(z)*l1(be)+180*l2(z)*l2(be)+2800*l3(z)*l3(be))
 la,lb,ka,kb=L(g*A),L(g*B),K(g*A),K(g*B);cl=can(a*kb-b*ka);ck=can(b*la-a*lb);D=can(la*kb-lb*ka);C=lambda z:can(cl*L(z)+ck*K(z));k=can(1+2*u-u*u);H=can(-2+u+4*u*u-u**3);assert can(2+3*u-12*u*u+4*u**3)==0
 H4=div(-(s**3/3-s*s-(A+B)*(s*s/2-s)+A*B*(s-1)),-4*one/3+2*(A+B)-2*A*B);D4=mondiv(C(g*s)-can(D*H4),can((s-A)*(s-B)),2)
 rN=can(k*(X-c)*C(xx)+(xx-X)*C(c));rd=can(k*(xx-c));a0=can(2*u*u*(u-1));a1=can(-2*u*(u-2)*(2*u-1));a2=can((u-2)*(u-1)**2);zz=1-X;ww=can((3*H-a2*(1+k))*(zz-g)-k*g*(3*a1/2+2*a2));vv=can(3*a0*(zz-g)*g*g+a1*(3*zz*zz*g/2-3*zz*g*g)+a2*(zz**3-3*zz*zz*g));M3=mondiv(ww*g*g*rd*C(X)-k*vv*rN,can((X-xx)*(X-c)),0);assert M3.degrees()[0]==3
 F=lambda t:can(sub(rN,0,t)*(t-be)*L(t));sites=[g*A,g*B,xx,c];Vdm=lambda ss:can(prod((ss[j]-t for i,t in enumerate(ss) for j in range(i+1,len(ss))),start=one));V0=Vdm(sites);vals=[div(F(g*A),a),div(F(g*B),b),can(D*rd*(xx-be)*L(xx)),can(D*(xx-c)*(c-be)*L(c))];Z=zero
 for i,t in enumerate(sites):
  rest=sites[:i]+sites[i+1:];Z+=(-1)**(3-i)*can(vals[i]*Vdm(rest)*prod((X-z for z in rest),start=one))
 G4=can(prod((X-z for z in sites),start=one));J3=mondiv(C(X)*can(Z)-can(D*V0*F(X)),G4,0);jc=div(ck*V0,g);J3=div(J3,jc)
 B3=mondiv(C(X)*sub(J3,0,g*s)-C(g*s)*J3,X-g*s,0);P=R.from_dict({(0,j,h,i,0,t):Q(n,d) for i,j,h,t,n,d in json.loads((Path(__file__).resolve().parent.parent/'sdirk-eight-clean-front-universal-fifth-clock/polynomials.json').read_text())['Star' if star else 'Arith']})
 print('genuine original sextic-field source',star,D4.degrees(),B3.degrees(),M3.degrees(),jc.degrees(),flush=True)
 S1=resultant(P,sub(B3,0,g*y),3);S2=resultant(B3,M3,0);print('actual fifth and seventh projections',star,S1.degrees(),S2.degrees(),flush=True)
 al=qres(D4,S1,2);bt=qres(D4,S2,2);print('genuine g degrees',star,al.degrees(),bt.degrees(),flush=True);return al,bt,D,cl,ck,L(be)
def quotient(f,b):
 bc,n=cof(b);q,r=divmod(can(f*bc),n)
 if r:return None
 assert can(q*b)==f;return q
def cuts(st):
 aa,bb,D,cl,ck,gauss=build(st);a=aa;D0=div(D,g)
 for nm,b in [('g',g),('head calibration',D0),('monic leading',cl),('Gaussian mark',gauss)]:
  n=0
  while (z:=quotient(a,b)) is not None:a=z;n+=1
  assert n==dict(zip(('g','head calibration','monic leading','Gaussian mark'),((24,4,4,2) if st else (21,4,3,0))))[nm];print('original entire diagonal guard division',st,nm,b.degrees()[1],n,a.degrees()[1],flush=True)
 return a,bb,cl,ck
if __name__=='__main__':
 for st in (True,False):cuts(st)
