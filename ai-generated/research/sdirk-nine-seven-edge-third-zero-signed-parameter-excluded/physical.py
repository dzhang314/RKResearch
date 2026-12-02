from model import *
from flint import nmod_poly as PP
from pathlib import Path
import importlib.util
f=Path(__file__).resolve().parent.parent/'sdirk-nine-seven-edge-third-double-fifth-matches-excluded/certify.py';sp=importlib.util.spec_from_file_location('paired_algebra',f);ob=importlib.util.module_from_spec(sp);sp.loader.exec_module(ob);Pair=ob.Pair
def gram(p,qp,K,z,tau,pi,cs):
 q=K(qp);u=K(min(int(y)for y,e in PP([-1,-2,1],p).roots()));O,I=K(0),K(1);g=hull(q,u,z,K,lambda x:I/x)[1];old,D,Y=g['old'],g['D'],g['Y'];c=old[-1];L,M=g['L'],g['m'];F_c=g['Fc_num']/g['sc'];S,bb=[tau,-Y,D],g['B'](tau);E=[pi,cs,I];L3=L(3);psi=lambda v:M(2,mul(S,v))-M(3,mul(bb,v));dc=psi(L3)/F_c;ac=M(3,mul(E,L3))/F_c;ws=[];w2=[]
 for j,h in enumerate(old):
  if j==4:a,d=ac,dc
  else:
   V=fac(old[:j]+old[j+1:4]);a=(M(3,mul(E,V))-ac*ev(V,c))/ev(V,h);d=(psi(V)-dc*ev(V,c))/ev(V,h)
  w=a/ev(E,h);ws.append(w);v=(ev(bb,h)*w+d)/ev(S,h);w2.append(v)
 m0=M(3,[I])-sum(ws);m1=M(3,[O,I])-sum(h*v for h,v in zip(old,ws));n0=M(3,L3)-F_c*ws[-1];n1=M(3,[O]+L3)-c*F_c*ws[-1];Pair.F=K;Pair.s=-cs;Pair.v=pi;r=Pair(0,1);s=Pair(-cs)-r;pa=lambda fs:[Pair(a)for a in fs];rw=(Pair(m1)-s*m0)/(r-s);rf=(Pair(n1)-s*n0)/(r-s);v=ev(pa(S),r);assert v.norm()!=0 and rw.norm()!=0
 w2r=ev(pa(bb),r)*rw/v;Fr=rf/rw
 def tr(v):return 2*v.a-cs*v.b
 def res(j,model,k):
  return M(2,[O]*j+model)-sum(b*h**j*((F_c if t==4 else O)**k)for t,(h,b)in enumerate(zip(old,w2)))-tr(w2r*r**j*Fr**k)
 m0=res(0,[I],0);m1=res(1,[I],0);n0=res(0,L3,1);n1=res(1,L3,1);Q=res(0,mul(L3,L3),2);m2=(Y*m1-tau*m0)/D
 return (m0*m2-m1*m1)*Q-(m2*n0**2-2*m1*n0*n1+m0*n1**2)
def quartic(p,qp,K,z,tau,pi,cs):
 q=K(qp);u=K(min(int(y)for y,e in PP([-1,-2,1],p).roots()));O,I=K(0),K(1);g=hull(q,u,z,K,lambda x:I/x)[1];old,D,Y=g['old'],g['D'],g['Y'];c=old[-1];L,M=g['L'],g['m'];F_c=g['Fc_num']/g['sc'];S,bb=[tau,-Y,D],g['B'](tau);E=[pi,cs,I];L3=L(3);psi=lambda v:M(2,mul(S,v))-M(3,mul(bb,v));dc=psi(L3)/F_c;ac=M(3,mul(E,L3))/F_c;rr=[]
 for j,h in enumerate(old):
  if j==3:continue
  if j==4:a,d=ac,dc
  else:
   V=fac(old[:j]+old[j+1:4]);a=(M(3,mul(E,V))-ac*ev(V,c))/ev(V,h);d=(psi(V)-dc*ev(V,c))/ev(V,h)
  w=a/ev(E,h);v=(ev(bb,h)*w+d)/ev(S,h);l=7*q-h;assert l!=0;y=ev(L(2),l);assert y!=0;b=v/y;md=(3*w-(l-4)*v+2*l*b)/4;node=fac(old[:j]+old[j+1:]);r4=M(4,node)/ev(node,h);rr.append([md,l*md,r4-ev(L(4),l)*b,-ev(L(4),h)*b])
 from itertools import permutations
 return sum(((-1)**sum(v[j]>v[k]for k in range(4)for j in range(k))*rr[0][v[0]]*rr[1][v[1]]*rr[2][v[2]]*rr[3][v[3]]for v in permutations(range(4))),O)
