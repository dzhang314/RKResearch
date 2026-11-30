from flint import nmod_mpoly_ctx,nmod_poly
from itertools import combinations,product
from math import prod
def hor(cs,z):
 v=0*z
 for c in list(cs)[::-1]:v=v*z+c
 return v
def pilot(p,v,fr,re,g=13,second=False):
 ll=[1,-20,90,-140,70];mm=[-1,12,-30,20];G=nmod_poly(ll,p);xi=0;C=nmod_mpoly_ctx.get(('u','s'),p);u,s=C.gens();one=C.constant(1);z=one-1;iv=lambda x:pow(int(x)%p,-1,p);A=(2+2*v)%p;B=(2-2*v if fr else 3+4*v)%p;m=(0 if fr else (1+6*v)*iv(2))%p;ha=(A-1)*iv(2)%p;hb=(B-1-m)*iv(2)%p;x=(1-g)%p;L=lambda y:hor(ll,y);M=lambda y:hor(mm,y);b0a=ha*iv(L(g*A))%p;b0b=hb*iv(L(g*B))%p;b1a=M(g*A)*iv(L(g*A))%p;b1b=M(g*B)*iv(L(g*B))%p;bt0=(b0b-b0a)*iv(B-A)%p;bt1=(b1b-b1a)*iv(B-A)%p;b0=lambda y:b0a+(y-A)*bt0;b1=lambda y:b1a+(y-A)*bt1
 def hs(y):return -(y**3*iv(3)-y*y-(A+B)*(y*y*iv(2)-y)+A*B*(y-1))*iv(-4*iv(3)+2*(A+B)-2*A*B)
 def div(P,Q):a,r=divmod(P,Q);assert not r;return a
 Den=div(M(g*s)-b1(s)*L(g*s),(s-A)*(s-B));Num=div(hs(s)-b0(s)*L(g*s),(s-A)*(s-B));slope=bt0*Den-bt1*Num;raw=lambda X:b0(X*iv(g))*L(X)*Den+(M(X)-b1(X*iv(g))*L(X))*Num
 k=1+2*u-u*u;H=-2+u+4*u*u-u**3;J=2+3*u-12*u*u+4*u**3;c=x-g*u;d=x-g*(2-u if re else 2*u);hx,hc,hd=map(raw,(x,c,d));T=div((2-u)*hc-u*hd+2*(u-1)*k*hx,u*(u-1)*(u-2)) if re else div(H*hd+2*J*hc-k*J*hx,u*u)
 rr=k if re else -k*J;n8=one if re else H;lp=L
 if second:tt=rr*(x-d)*Den;rho=lambda y:(y-d)*rr*hx+(x-y)*n8*hd
 else:tt=k*(x-c)*Den;rho=lambda y:(y-c)*k*hx+(x-y)*hc
 sites=[one*g*A,one*g*B,g*s,one*x,c,d];rs=[tt*ha,tt*hb,tt*hs(s),one,k,rr];vs=[rho(y) for y in sites[:3]]+[one,one,n8];F=z
 for i,y in enumerate(sites):
  js=[j for j in range(6) if j!=i];F+=(-1)**i*lp(y)*vs[i]*prod([rs[j] for j in js],start=one)*prod([sites[b]-sites[a] for a,b in combinations(js,2)],start=one)
 rawF=F
 guards={'u':u,'d-x':d-x,'d-c':d-c,'k':k,'H':one if re else H,'J':one if re else J,'den':Den,'num':Num,'slope':slope,'sA':s-A,'sB':s-B,'sx':g*s-x}
 for j,y in enumerate(sites):
  for i,t in enumerate(sites[:j]):guards[str(j)+'-'+str(i)]=one*(y-t)
 def clean(f):
  for nm,b in guards.items():
   cut=[]
   while (c0:=f.gcd(b)).total_degree()>0:f=f//c0;cut.append(c0.degrees())

  return f
 F=clean(F);R=T.resultant(F,0);dc=R.to_dict();P0=nmod_poly([int(dc.get((0,i),0)) for i in range(R.degrees()[1]+1)],p);P=P0;cuts=[]
 for nm,gate in guards.items():
  if gate.degrees()[0]==0 and gate.degrees()[1]>0:
   di=gate.to_dict();gg=nmod_poly([int(di.get((0,i),0)) for i in range(gate.degrees()[1]+1)],p)
   while (a:=P.gcd(gg)).degree()>0:P=P//a;cuts.append((nm,a.degree()))
 return locals()
