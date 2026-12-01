from flint import fmpq_mpoly_ctx,fmpq as Q
from itertools import product
from functools import lru_cache
R=fmpq_mpoly_ctx.get(('g','y','s','v'));g,y,s,v=R.gens();o=R.constant(1);zero=o-1;jv=v*v-Q(1,2)
def coef(f,j,n):return R.from_dict({tuple(0 if i==j else h for i,h in enumerate(e)):c for e,c in f.to_dict().items() if e[j]==n})
def det(rows,can):
 n=len(rows);acc={0:o}
 for row in rows:
  tmp={}
  for mask,w in acc.items():
   for j,z in enumerate(row):
    if mask>>j&1 or not z:continue
    h=mask|1<<j;tmp[h]=tmp.get(h,zero)+(-1)**((mask>>(j+1)).bit_count())*can(w*z)
  acc=tmp
 return can(acc[(1<<n)-1])
def res(f,h,j,can):
 m,n=f.degrees()[j],h.degrees()[j];ff=[coef(f,j,i) for i in range(m,-1,-1)];hh=[coef(h,j,i) for i in range(n,-1,-1)]
 return det([[zero]*k+ff+[zero]*(n-1-k) for k in range(n)]+[[zero]*k+hh+[zero]*(m-1-k) for k in range(m)],can)
@lru_cache(None)
def original(st):
 A=2+2*v;B=2-2*v if st else 3+4*v;m=zero if st else (1+6*v)/2;a=(A-1)/2;b=(B-1-m)/2
 rel=(s**3-(3+3*(A+B)/2)*s*s+3*(A+B+A*B)*s-3*A*B)%jv
 def can(z):return ((z%jv)%rel)%jv
 def sub(z,i,t):return can(sum((coef(z,i,j)*t**j for j in range(z.degrees()[i]+1)),zero))
 def adj(z):
  z=can(z);cols=[]
  for j in range(3):h=can(z*s**j);cols.append([coef(h,2,i) for i in range(3)])
  aa,bb,cc=cols
  h=can((bb[1]*cc[2]-bb[2]*cc[1])+(cc[1]*aa[2]-cc[2]*aa[1])*s+(aa[1]*bb[2]-aa[2]*bb[1])*s*s)
  n0=can(h*z);assert n0.degrees()[2]==0;n1=coef(n0,3,0)-v*coef(n0,3,1);qh=can(h*n1);nn=can(z*qh);assert nn.degrees()[2:]==(0,0);return qh,nn
 def div(z,t,required=True):
  z=can(z);t=can(t);h,n=adj(t);q,r=divmod(can(z*h),n)
  if r:
   assert not required;return None
  assert can(q*t)==z;return q
 L=lambda t:can((1+t*(-20+t*(90+t*(-140+70*t))))/70);bet=g*s;l1=lambda z:z-Q(1,2);l2=lambda z:can(z*z-z+Q(1,6));l3=lambda z:can(z**3-Q(3,2)*z*z+Q(3,5)*z-Q(1,20));K=lambda z:can(1+12*l1(z)*l1(bet)+180*l2(z)*l2(bet)+2800*l3(z)*l3(bet))
 la,lb,ka,kb=L(g*A),L(g*B),K(g*A),K(g*B);cl=can(a*kb-b*ka);ck=can(b*la-a*lb);D=can(la*kb-lb*ka);C=lambda t:can(cl*L(t)+ck*K(t))
 tA=can(A**3-A**4/4+2*a);tB=can(B**3-B**4/4+2*b+m*A**3);lst=[A,B,s];rr0=[a,b,zero]
 def at(Y,h,d,ni):
  m0=can(d*(Y-1)-2*h);m1=can(d*(Y**2/2-Y)-2*h);m2=can(d*(Y**3/3-Y*Y)-4*h/3)
  if ni==2:q=div(B*m0-m1,B-A);ww=[q,m0-q]
  else:
   ww=[]
   for j,t in enumerate(lst):
    e,f=[z for i,z in enumerate(lst) if i!=j];ww.append(div(m2-(e+f)*m1+e*f*m0,(t-e)*(t-f)))
  tt=can(d*(Y**3-Y**4/4)+2*h+sum((w*z**3 for w,z in zip(ww,lst)),zero));al=can(h+sum((w*z for w,z in zip(ww,rr0)),zero));rr=lambda z,xa,xb:can(a*b*(B-A)*z-h*(b*(B-Y)*xa+a*(Y-A)*xb))
  return rr(can(d*L(g*Y)),la,lb),rr(tt,tA,tB),rr(al,a,b+m*a)
 l4,t4,h4=at(s,zero,o,2);l5,t5,h5=at(y,C(g*y),D,3);gap=can((y-A)*(y-B));ft=div(l4*t5-t4*l5,gap);fa=div(l4*h5-h4*l5,gap);pa=res(ft,fa,1,can);print('original marked fourth fifth-parent grades',st,ft.degrees(),fa.degrees(),pa.degrees(),flush=True);assert pa.degrees()[0]==84
 residue=pa
 for nm,h,en in [('g',g,9),('head',div(D,g),2),('leading C',cl,1),('Gaussian mark',L(bet),3),('smooth at deficient fourth',div(C(bet),g),1)]:
  n=0
  while (t:=div(residue,h,False)) is not None:residue=t;n+=1
  print('original marked fourth paid',st,nm,h.degrees()[0],n,residue.degrees()[0],flush=True);assert n==en
 assert residue.degrees()[0]==30;return residue,ft,fa,cl,ck
if __name__=='__main__':
 for st in (True,False):original(st)
