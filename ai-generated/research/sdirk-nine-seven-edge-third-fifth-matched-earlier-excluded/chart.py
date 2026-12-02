from pathlib import Path
import sys
pre=Path(__file__).resolve().parent.parent/'sdirk-nine-seven-edge-third-fifth-matched-third-excluded';sys.path.insert(0,str(pre))
from marked import hull,mul,ev,fac,minors,clear
def gather(q,u,z,cn,iv,ci):
 O,I=cn(0),cn(1);_,g=hull(q,u,z,cn,iv);old,D,Y,L,M,II,sc=g['old'],g['D'],g['Y'],g['L'],g['m'],g['I'],g['sc'];c=old[-1];h=old[ci];U=fac(old[:4]);Uc=ev(U,c);tau=h*(Y-D*h);S=[tau,-Y,D];B=g['B'](tau);L2,L3=L(2),L(3);bc=ev(B,h);psi=lambda f:M(2,mul(f,S))-M(3,mul(f,B));k0=psi(L3);ell=[II,-I];lp=[L2[0]+II*L2[1]+II**2*L2[2],-L2[1]-2*II*L2[2],L2[2]]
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
 Vs=[fac(old[:i]+old[i+1:4]) for i in range(4)]
 def AA(E,j):return Uc*M(3,mul(E,Vs[j]))-sc*M(3,mul(E,L3))*ev(Vs[j],c)
 dd=[Uc*psi(V)-sc*k0*ev(V,c)for V in Vs];a,rhs=AA([-h,I],ci),AA([O,-h,I],ci);b=bc*AA([I],ci)+dd[ci]
 def marked(j,w):
  E=[h*j+bc*w,-h-j,I];v=M(3,mul(E,L3));rows=[]
  for k,o in enumerate(old):
   if k==ci:continue
   if k==4:aa=sc*v;d0=sc*k0;gl=Uc-sc*ev(L3,c);G0=sc
   else:aa=AA(E,k);d0=dd[k];gl=-ev(L3,o);G0=I
   W=ev(B,o)*aa+ev(E,o)*d0;sp=ev(S,o);ll=II-o;ll2=ev(L2,ll);A=(2*ll-(ll-4)*ll2)*W+3*ll2*sp*aa;rows.append([G0*A,G0*ll*A,4*ll*W*gl,((ll-4)*W-3*sp*aa)*gl])
  assert bc*AA(E,ci)+ev(E,h)*dd[ci]==O
  ref=lambda f:M(3,f[:6]);ew=sc*v-ref(mul(E,U));ef=-ref(mul(mul([-c,I],E),L3))
  fW=lambda f:ref(f)+(f[6]if len(f)>6 else O)*ew
  fF=lambda f:ref(mul(f,L3))+(f[3]if len(f)>3 else O)*ef
  R=[fW([O]+P)+delta([O]+pd),fW([O]+mul(ell,P))+delta([O]+mul(ell,pd)),fF([O]+X0)-fW([O]+mul(X0,L3))+dg([O]+scale(ell,4)),fF([O]+X1)-fW([O]+mul(X1,L3))+dg([O,II-4,-I])];assert R[0]==O
  rows.append(R);return rows
 guards=[('zu',z-old[0]),('zv',z-old[1]),('zt',z-old[2]),('zc',z-c),('sc',sc),('D',D),('B',bc)]+[('gap'+str(j),Y-D*(h+o))for j,o in enumerate(old)]
 return (a,b,rhs,bc,dd[ci]),marked,guards
def parametrise(q,u,z,ci,cn,iv,dg,dr):
 O,I=cn(0),cn(1);(a,b,rhs,bc,dh),mk,gu=gather(q,u,z,cn,iv,ci);history=[]
 for k,g in gu[:4]:
  while all(dr(x,g)[1]==O for x in (a,b,rhs)):
   history.append(k);a,b,rhs=[dr(x,g)[0]for x in(a,b,rhs)]
 assert dg(a.gcd(b))==0
 a0,a1=a,b;x0,x1=O,I
 while a1!=O:
  qt,re=dr(a0,a1);a0,a1=a1,re;x0,x1=x1,x0-qt*x1
 invb=x0*iv(a0);w0=dr(-rhs*invb,a)[1];j0,r=dr(rhs+b*w0,a);assert r==O
 y0,y1=mk(j0,w0),mk(j0+b,w0+a);rows=[[[x,y-x]for x,y in zip(r,s)]for r,s in zip(y0,y1)];ff,rs,ms=clear(rows,gu,O,I,dg,dr)
 return ff,dict(history=history,a=a,b=b,j0=j0,w0=w0,bc=bc,dh=dh,rs=rs,ms=ms,ab=[dg(x)for x in [a,b,rhs,j0,w0,bc,dh]],dsp=[[dg(v)for v in f]for f in ff])
