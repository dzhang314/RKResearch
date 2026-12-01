from functools import reduce
from flint import fmpz_mpoly_ctx as ZZ,fmpz_mod_mpoly_ctx as MM,fmpz_poly as Z,nmod_poly as FF
from time import monotonic
import sys
from pathlib import Path
R=Path(__file__).resolve().parent;sys.path.insert(0,str(R.parent/'sdirk-eight-depth-nine-first-ratios-algebraically-dependent'));import algebra as m
def add(a,b):return [(a[i]if i<len(a)else 0)+(b[i]if i<len(b)else 0)for i in range(max(len(a),len(b)))]
def scale(a,c):return [q*c for q in a]
def mul(a,b):return [sum(a[i]*b[k-i]for i in range(max(0,k+1-len(b)),min(k+1,len(a))))for k in range(len(a)+len(b)-1)]
def val(q,x):
 a=0
 for y in q[::-1]:a=a*x+y
 return a
def cut(q,r):
 a=[q[-1]]
 for c in q[-2:0:-1]:a.append(c+r*a[-1])
 assert (q[0]+a[-1]*r).is_zero();return a[::-1]
def prim(a):
 h=reduce(lambda q,r:q.gcd(r),a);return [q//h for q in a],h
def tensor(g,u,phase):
 beta=1+2*u-u*u;k=4*u-beta*(2-u);j=4*u**3-12*u*u+3*u+2
 dh=2*u*u*k;ph=2*u*u*beta*j;cs=[1+0*u,1+u,1+2*u];ll=lambda z:70*z**4-140*z**3+90*z*z-20*z+1
 def it(vals):
  vals=[vals[0],-2*vals[1],vals[2]];return reduce(add,[scale([cs[(i+1)%3]*cs[(i+2)%3],-cs[(i+1)%3]-cs[(i+2)%3],1],w)for i,w in enumerate(vals)])
 d=it([k,k*beta,-beta*j]);p=it([beta*j*ll(g*cs[0]),j*ll(g*cs[1]),-k*ll(g*cs[2])]);dd=g*d[1]+d[2];pp=g*p[1]+p[2]
 dc=4*g*g*d[0]+2*g*d[1]+d[2];pc=4*g*g*p[0]+2*g*p[1]+p[2];de=pc*d[2]-dc*p[2]
 od,op=dd,pp;cross=op*d[2]+od*p[2]
 if phase==-1:dd,pp=d[2],p[2]
 A=add(scale(p,dd),scale(d,-pp));B=dh*pp
 D=add([-6*dh,6*dh],[-3*beta*d[1]-2*d[2]*(beta-1),-2*d[2]*(beta+1)])
 N=scale(add([0,6*d[0],3*d[1],2*d[2]],scale(d,-6)),beta)
 L=[1,-20*g,90*g*g,-140*g**3,70*g**4]
 U6=reduce(add,[scale(mul(L,mul(D,D)),ph*dd),scale(mul(A,mul(N,D)),-1),scale(mul(N,N),-B)])
 for t in cs:U6=cut(U6,t)
 Q4,h=prim(U6);poles=[val(D,x)for x in cs];return Q4,h,de,od,op,poles,cross
def build(p=0,phase=1):
 ZC=MM.get(('g','u'),p)if p else ZZ.get(('g','u'));g,u=ZC.gens();Q,cm,de,dd,pp,poles,cross=tensor(g,u,phase)
 co,J=m.core(g,u,u);h=g**4*u**6*(u-1)**4*(u-2)**2;co=[z//h for z in co];D=reduce(lambda x,y:x.gcd(y),co)
 if not p:D=D//D.content()
 Rows=[]
 for r in J[:2]:
  assert r[1]==r[2];ls,c=prim([r[0],g*r[1],g*g*r[3]]);Rows.append((ls,c))
 (a,b,c),(d,e,f)=[x[0]for x in Rows];J=b*f-c*e;S=c*d-a*f;T=a*e-b*d;out,cont=prim([J,S,T]);J,S,T=out
 C1=Q[1]*J**2+Q[2]*S*J+Q[3]*(S*S-T*J);C0=Q[0]*J**2-Q[2]*T*J-Q[3]*S*T;cc,h2=prim([C1,C0])
 return g,u,D,Q,{'Qsrc':cm,'parE':de,'parO':dd,'parP':pp,'p0':poles[0],'p1':poles[1],'p2':poles[2],'Tsrc':Rows[0][1],'Bsrc':Rows[1][1],'STsrc':cont,'piv':J,'disc':S*S-4*T*J,'Rsrc':h2,'R0':cc[1],'R1':cc[0],'S':S,'T':T,'cross':cross,'trace':2*cc[1]*J+cc[0]*S,**{'hit'+str(i):J*x*x-S*x+T for i,x in enumerate([1,1+u,1+2*u])}}
