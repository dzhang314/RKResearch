"""Degree-eight original number field, exact paid gap divisions, and univariate determinant interpolation."""
from flint import fmpq_poly as QP,fmpq as Rat,fmpq_mpoly_ctx
from functools import lru_cache
from itertools import combinations
from math import prod
CF=fmpq_mpoly_ctx.get(('u','s','t'));u,s,t=CF.gens();one=CF.constant(1);zero=one-1;tp=QP([0,1]);L=[1,-20,90,-140,70];L3=[-1,12,-30,20]
def hor(q,z):
 x=z*0
 for a in list(q)[::-1]:x=x*z+a
 return x
# For theta=xi+v, L(theta-v)=A(theta)+v B(theta), 2v^2=1.
A=QP([]);B=QP([])
for w in L[::-1]:A,B=A*tp-B/2+w,B*tp-A
MOD=A*A-B*B/2;MOD=MOD/MOD.leading_coefficient();assert MOD.degree()==8 and len(MOD.factor()[1])==1
def inv(f):
 c,a,b=f.xgcd(MOD);assert c.degree()==0;return (a/c[0])%MOD
vv=(-A*inv(B))%MOD;xx=(tp-vv)%MOD;assert (vv*vv*2-1)%MOD==0 and hor(L,xx)%MOD==0
def const(q):return CF.from_dict({(0,0,i):a for i,a in enumerate(q.coeffs()) if a})
rel=const(MOD)
def can(q):return q%rel
def kq(q):
 d=q.to_dict();assert all(i==j==0 for i,j,k in d);return QP([d.get((0,0,k),0) for k in range(q.degrees()[2]+1)])
def ix(q):return const(inv(kq(q)))
def rows(P,idx):
 ds=P.to_dict();a=[]
 for i in range(P.degrees()[idx]+1):a.append(CF.from_dict({tuple(0 if j==idx else c for j,c in enumerate(m)):w for m,w in ds.items() if m[idx]==i}))
 return a
def div(f,b,idx):
 # Every divisor has a constant nonzero leading coefficient in its chosen main variable.
 z=(u,s)[idx];d=b.degrees()[idx];h=ix(rows(b,idx)[-1]);q=zero;w=can(f);b=can(b)
 while w and w.degrees()[idx]>=d:
  e=w.degrees()[idx]-d;n=can(rows(w,idx)[-1]*h)*z**e;q+=n;w=can(w-n*b)
 assert not w and can(q*b)==can(f);return q
def pv(q,Z):
 x=zero
 for a in list(q)[::-1]:x=can(x*Z+a)
 return x
@lru_cache(None)
def chart(fr,re):
 v=const(vv);xi=const(xx);g=1-xi;x=xi;A=2+2*v;B=2-2*v if fr else 3+4*v;m=zero if fr else (1+6*v)/2;ha=(A-1)/2;hb=(B-1-m)/2;zA=can(g*A);zB=can(g*B);a0=can(ha*ix(pv(L,zA)));b0=can(hb*ix(pv(L,zB)));a1=can(pv(L3,zA)*ix(pv(L,zA)));b1=can(pv(L3,zB)*ix(pv(L,zB)));bt0=can((b0-a0)*ix(B-A));bt1=can((b1-a1)*ix(B-A));base=lambda y:can(a0+(y-A)*bt0);K0=lambda y:can(pv(L3,can(g*y))-can(a1+(y-A)*bt1)*pv(L,can(g*y)));fac=ix(can(-4*one/3+2*(A+B)-2*A*B));H4=can(-fac*(s**3/3-s*s-(A+B)*(s*s/2-s)+A*B*(s-1)))
 Den=div(div(K0(s),s-A,1),s-B,1);Num=div(div(can(H4-base(s)*pv(L,can(g*s))),s-A,1),s-B,1);slope=can(bt0*Den-bt1*Num);assert (Den.degrees()[1],Num.degrees()[1],slope.degrees()[1])==(3,3,2)
 def raw(X):y=can(X*ix(g));return can(base(y)*pv(L,X)*Den+K0(y)*Num)
 k=1+2*u-u*u;H=-2+u+4*u*u-u**3;J=2+3*u-12*u*u+4*u**3;c=x-g*u;d=x-g*(2-u if re else 2*u);hx,hc,hd=map(raw,(x,c,d));T=div(can((2-u)*hc-u*hd+2*(u-1)*k*hx),u*(u-1)*(u-2),0) if re else div(can(H*hd+2*J*hc-k*J*hx),u*u,0)
 lp=[];z=one*70
 for h in L[3::-1]:lp.insert(0,z);z=can(z*xi+h)
 assert not z;S=[zA,zB,g*s,c,d];ts=can(k*(x-c)*Den);td=can((k if re else -k*J)*(x-d)*Den);F=[]
 for second,tt in ((False,ts),(True,td)):
  r8=k if re else -k*J;n8=one if re else H
  rho=(lambda z:can((z-c)*k*hx+(x-z)*hc)) if not second else (lambda z:can((z-d)*r8*hx+(x-z)*n8*hd))
  rr=[can(tt*ha),can(tt*hb),can(tt*H4),k,r8];pp=[rho(z) for z in S[:3]]+[one,n8];f=zero
  for i,z in enumerate(S):
   js=[k for k in range(5) if k!=i];q=can((-1)**i*pv(lp,z)*pp[i])
   for j in js:q=can(q*rr[j])
   for j,k0 in combinations(js,2):q=can(q*(S[k0]-S[j]))
   f+=q
  cx=d if second else c
  cuts=[(k,4,0),(Den,2,1),(s-A,1,1),(s-B,1,1),(cx-zA,1,0),(cx-zB,1,0),(cx-g*s,1,0)]
  if re:cuts += [(d-x if second else u,3,0),(d-c,1,0)]
  else:cuts += [(u,4,0)]+([(J,3,0)] if second else [])
  for cut,e,idx in cuts:
   for j in range(e):f=div(f,cut,idx)
  assert f.degrees()[:2]==((5,6) if re else (8,6));F.append(f)
 assert T.degrees()[:2]==((2,3) if re else (6,3));return T,F[0],F[1],Den,Num,slope
def fieldrows(P):
 a=rows(P,0);return [[kq(w) for w in rows(q,1)] for q in a]
def hq(a,z):return hor(a,QP([z]))%MOD
def kpow(a,n,m):return (a**n)%m
def res(a,b):
 A=list(a);B=list(b)
 def trim(x):
  while x and not x[-1]:x.pop()
  return x
 A,B=trim(A),trim(B);m,n=len(A)-1,len(B)-1
 if min(m,n)<0:return QP([])
 if n==0:return kpow(B[0],m,MOD)
 if m<n:return (-1)**(m*n)*res(B,A)
 r=A.copy();lc=inv(B[-1])
 while len(r)>=len(B):
  d=len(r)-len(B);c=(r[-1]*lc)%MOD
  for j,z in enumerate(B):r[d+j]=(r[d+j]-c*z)%MOD
  trim(r)
 if not r:return QP([])
 return (((-1)**(m*n))*kpow(B[-1],m-len(r)+1,MOD)*res(B,r))%MOD
@lru_cache(None)
def projection(fr,re):
 T,F,Fd,Den,Num,slope=chart(fr,re);tr,ff=map(fieldrows,(T,F));m,n=len(tr)-1,len(ff)-1;ds=T.degrees()[1]*n+F.degrees()[1]*m;vals=[]
 # Lagrange/Newton interpolation of the full padded Sylvester determinant in s.
 for j in range(ds+1):
  e=[hq(r,j) for r in tr];f=[hq(r,j) for r in ff]
  # Use the padded degrees rather than silently interpreting two leading drops as a finite determinant.
  de=max((i for i,x in enumerate(e) if x),default=-1);df=max((i for i,x in enumerate(f) if x),default=-1)
  if de<0 or df<0 or (de<m and df<n):r=QP([])
  elif de<m:r=((-1)**((m-de)*n)*kpow(f[-1],m-de,MOD)*res(e,f))%MOD
  elif df<n:r=(kpow(e[-1],n-df,MOD)*res(e,f))%MOD
  else:r=res(e,f)
  vals.append(r)
 out=zero;bas=one
 for j in range(ds+1):
  out=can(out+bas*const(vals[0]));bas=bas*(s-j)/(j+1);vals=[b-a for a,b in zip(vals,vals[1:])]
 assert out.degrees()[1]==(27 if re else 58)
 if not re:out=div(out,slope,1)
 assert out.degrees()[1]==(27 if re else 56);print('original degree-eight field, paid determinants, genuine fourth',fr,re,ds,out.degrees()[1],flush=True);return out
if __name__=='__main__':
 for fr in (True,False):
  for re in (True,False):
   projection(fr,re)
