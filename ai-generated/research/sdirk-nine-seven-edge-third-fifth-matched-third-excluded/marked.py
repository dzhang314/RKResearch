from pathlib import Path
import sys
prior=Path(__file__).resolve().parent.parent/'sdirk-nine-seven-edge-third-double-fifth-matches-excluded';sys.path.insert(0,str(prior))
from hull import hull,mul,ev,fac
from pencil import minors
from itertools import combinations
def total(q,u,z,cn,iv):
 O,I=cn(0),cn(1);_,g=hull(q,u,z,cn,iv);old,D,Y,L,M,II,sc=g['old'],g['D'],g['Y'],g['L'],g['m'],g['I'],g['sc'];c=old[-1];U=fac(old[:4]);Uc=ev(U,c);tau=c*(Y-D*c);S=[tau,-Y,D];B=g['B'](tau);L2,L3,L4=L(2),L(3),L(4);fc=ev(B,c);psi=lambda f:M(2,mul(f,S))-M(3,mul(f,B));k0=psi(L3);n0=M(3,mul([-c,I],L3));n1=M(3,[O]+mul([-c,I],L3));partner=n1*iv(n0);j1=(fc*M(3,L3)+k0)*iv(n0);ell=[II,-I];lp=[L2[0]+II*L2[1]+II**2*L2[2],-L2[1]-2*II*L2[2],L2[2]]
 def plus(*fs):return [sum((v[j]for v in fs if j<len(v)),O)for j in range(max(map(len,fs)))]
 def scale(f,s):return [x*s for x in f]
 def divu(f):
  f=[cn(0)+k for k in f];b=[O]*max(0,len(f)-4)
  for j in range(len(f)-1,3,-1):
   r=f[j];b[j-4]=r
   for i,k in enumerate(U):f[j-4+i]-=r*k
  return f[:4],b
 def delta(f):
  r,b=divu(f);return psi(r)+sc*k0*ev(b,c)
 def dg(f):return k0*ev(f,c)-delta(mul(L3,f))
 pd=plus(scale(ell,2),scale(mul([II-4,-I],lp),-1));P=plus(mul(pd,B),scale(mul(lp,S),3));X0=scale(mul(ell,B),4);X1=plus(mul([II-4,-I],B),scale(S,-3))
 def nz(k):
  J=partner+j1*k;E=[c*J+fc*k,-c-J,I];v=M(3,mul(E,L3));assert v==-k*k0
  rows=[]
  for j,o in enumerate(old[:4]):
   f=fac(old[:j]+old[j+1:4]);AA=Uc*M(3,mul(E,f))-sc*v*ev(f,c);DD=Uc*psi(f)-sc*k0*ev(f,c);W=ev(B,o)*AA+ev(E,o)*DD;d=ev(S,o);l=II-o;ll=ev(L2,l);gg=-ev(L3,o);A=(2*l-(l-4)*ll)*W+3*ll*d*AA;rows.append([A,l*A,4*l*W*gg,((l-4)*W-3*d*AA)*gg])
  # Hat mu3 extends to X^6 by assigning 0, then the unit-mononomial correction cancels it.
  ref=lambda f:M(3,f[:6]);ew=sc*v-ref(mul(E,U));ef=-ref(mul(mul([-c,I],E),L3))
  fW=lambda f:ref(f)+(f[6]if len(f)>6 else O)*ew
  fF=lambda f:ref(mul(f,L3))+(f[3]if len(f)>3 else O)*ef
  r=[fW([O]+P)+delta([O]+pd),fW([O]+mul(ell,P))+delta([O]+mul(ell,pd)),fF([O]+X0)-fW([O]+mul(X0,L3))+dg([O]+scale(ell,4)),fF([O]+X1)-fW([O]+mul(X1,L3))+dg([O,II-4,-I])];assert r[0]==O
  rows.append(r);return rows
 a,b=nz(O),nz(I);rows=[[[v,w-v]for v,w in zip(r,s)]for r,s in zip(a,b)]
 guards=[('zu',z-old[0]),('zv',z-old[1]),('zt',z-old[2]),('zc',z-c),('sc',sc),('D',D),('Bc',fc)]+[('gap'+str(j),Y-D*(c+oo))for j,oo in enumerate(old)]
 return rows,guards,(fc,k0),dict(B=B,S=S,Ecoeff=(partner,j1,fc),old=old)
def clear(rows,gu,O,I,degree,divrem):
 def strip(a):
  used=[]
  for n,g in gu:
   if degree(g)<=0:continue
   while True:
    d=[divrem(k,g)for k in a]
    if not all(r==O for k,r in d):break
    a=[k for k,r in d];used.append(n)
  return a,used
 rr=[];rowids=[]
 for x in rows:
  y,use=strip([a for f in x for a in f]);rr.append([y[2*i:2*i+2] for i in range(4)]);rowids.append(use)
 ff=[];mids=[]
 for ix,m in minors(rr,O,I):
  v,u=strip(m);ff.append(v);mids.append(u)
 return ff,rowids,mids
