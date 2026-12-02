from pathlib import Path
import sys
pz=Path(__file__).resolve().parents[2]/'research/sdirk-nine-seven-edge-third-free-second-clock-finite';sys.path.insert(0,str(pz))
from forms import *
def samples(q,u,z,cn,iv):
 O,I=cn(0),cn(1);_,g=hull(q,u,z,cn,iv);old,D,Y,L,M,II,sc=g['old'],g['D'],g['Y'],g['L'],g['m'],g['I'],g['sc'];c=old[-1];U=fac(old[:4]);V=fac(old);L3,L4=L(3),L(4);ell=[II,-I];lp=[L(2)[0]+II*L(2)[1]+II**2*L(2)[2],-L(2)[1]-2*II*L(2)[2],L(2)[2]]
 def plus(*fs):return [sum((v[j]for v in fs if j<len(v)),O)for j in range(max(map(len,fs)))]
 def scale(f,s):return [x*s for x in f]
 def comp(f,x):
  p=[O]
  for k in reversed(f):p=plus(mul(p,x),[k])
  return p
 L4p=comp(L4,ell);pd=plus(scale(ell,2),scale(mul([II-4,-I],lp),-1));ref=lambda f:M(3,f[:6])
 def rem(f,U):
  d=len(U)-1;f=[cn(0)+k for k in f];b=[O]*max(0,len(f)-d)
  for j in range(len(f)-1,d-1,-1):
   r=f[j];b[j-d]=r
   for i,k in enumerate(U):f[j-d+i]-=r*k
  return f[:d],b
 def calc(t,E):
  S=[t,-Y,D];B=g['B'](t);psi=lambda f:M(2,mul(f,S))-M(3,mul(f,B));k=psi(L3);ew=sc*M(3,mul(E,L3))-ref(mul(E,U));A=plus(mul(pd,B),scale(mul(lp,S),3))
  def W(f):return ref(f)+(f[6] if len(f)>6 else O)*ew
  def d(f):
   rr,b=rem(f,U);return psi(rr)+sc*k*ev(b,c)
  p0,p1=scale(ell,4),[II-4,-I];T0=mul(p0,B);T1=plus(mul(p1,B),scale(S,-3));g0=scale(mul(ell,lp),4);g1=scale(ell,2);row=[]
  for x in([I],ell,mul(ell,ell)):row.append(W(mul(x,A))+d(mul(x,pd)))
  r4=lambda f:M(4,rem(f,V)[0])
  w4=lambda f:M(3,mul(L4,rem(f,E)[0]))
  for tb,td,ga in((T0,p0,g0),(T1,p1,g1)):row.append(r4(mul(ga,S))-W(mul(L4p,tb))-d(mul(L4p,td)))
  for tb,td in ((T0,p0),(T1,p1)):row.append(w4(tb)-W(mul(L4,tb))-d(mul(L4,td)))
  return row
 def T(t):
  a,b,c=[calc(t,e)for e in([O,O,I],[I,O,I],[O,I,I])];return [[v,w-v,x-v]for v,w,x in zip(a,b,c)]
 r,s=T(O),T(I);return [[[a,b-a]for a,b in zip(v,w)]for v,w in zip(r,s)]
if __name__=='__main__':
 from field import C,z,q,u,one,dg
 R=samples(C(q),C(u),z,C,lambda a:one/a);print([[max(dg(x[k])for x in s)for k in range(2)]for s in R])
