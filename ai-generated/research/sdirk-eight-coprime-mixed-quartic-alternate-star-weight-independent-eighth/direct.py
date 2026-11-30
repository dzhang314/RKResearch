from certify import *
from projectors import ures
from flint import nmod
from sympy import sqrt_mod
def grid(p):
 F,J,H=planes();(P,Q),_=spectra()
 cv=lambda q:M([int(a.p)*pow(int(a.q),-1,p)%p for a in Qq(q).coeffs()],p)
 for G,R in zip((J,H),(P,Q)):
  m,n=F.degrees()[1],G.degrees()[1];degree=F.degrees()[2]*n+G.degrees()[2]*m
  vv=[[cv(a) for a in qrows(z)] for z in (F,G)];z=cv(R);rho=None
  for i in range(degree+2):
   f,h=[M([c(i) for c in V],p) for V in vv];v=ures(f,h,m,n)
   if rho is None and z(i):rho=v/z(i)
   if rho is not None:assert v==rho*z(i) and rho!=0
  assert rho is not None;print('complete fixed-grade unprojected Sylvester grid; modulus and sample count',p,m,n,degree+2,z.degree(),flush=True)
def literal(p,V,nt=23,ns=31):
 N=lambda k:nmod(k,p);P=lambda a:M(a,p);x=P([0,1]);o=N(1);A=2+N(V);B=2-N(V);ha=(A-1)/2;hb=(B-1)/2;E=(x-A)*(x-B)
 def ip(nodes,vs):
  w=P([]);D=P([1])
  for j,k in zip(nodes,vs):w+=D*((k-w(j))/D(j));D*=x-j
  return w
 def ex(z,h):a,b=divmod(z,h);assert b.is_zero();return a
 def charts(poly,t):
  ds=poly.to_dict();rr={}
  for (i,j,k,v,w),a in ds.items():
   assert v==w==0;rr[i,j]=rr.get((i,j),N(0))+N(int(a.p))/N(int(a.q))*t**k
  return [P([rr.get((i,j),N(0)) for j in range(poly.degrees()[1]+1)]) for i in range(poly.degrees()[0]+1)]
 def value(z,q):return P([i(q) for i in z])
 def prop(a,b):return not a.is_zero() and not b.is_zero() and a*b.leading_coefficient()==b*a.leading_coefficient()
 H=(A*B-(A+B+A*B)*x+(1+(A+B)/2)*x*x-x**3/3)/(-4*o/3+2*(A+B)-2*A*B);assert H(A)==ha and H(B)==hb
 S0,T0,W0,F,J,guard=source();_,G1,G2=planes();cnt=0;pa=x**3-4*x*x-x+2;rhos=[None,None]
 for ti in range(p):
  t=N(ti);U=t+1;u=t-4;n=u**4+30*u*u-40*u+105;d=8*u**4+20*u**3+180*u*u+100*u+220
  if U==0 or n==0:continue
  C=x**3-3*U*x*x/2+3*U*U*x/5-U**3/20;L=x**4-2*U*x**3+9*U*U*x*x/7-2*U**3*x/7+U**4/70;ell=ip((A,B),(L(A)/ha,L(B)/hb));sample=0;pro=[charts(z,t) for z in (S0,T0,W0,J,G1,G2)];sig=d/n
  for si in range(p):
   s=N(si);Y=sig-s;q=s*Y;pegs=[A,B,s,Y];hh=[H(i) for i in pegs]
   if len(set(map(int,pegs+[t])))!=5 or any(k==0 for k in hh):continue
   m0=s-1-2*H(s);m1=s*s/2-s-2*H(s);ra=((B*m0-m1)/(B-A)*ha+(m1-A*m0)/(B-A)*hb)/E(s)
   def fifth(h):
    v=[Y-1-2*h,Y*Y/2-Y-2*h,Y**3/3-Y*Y-4*h/3];return sum((v[2]-(j+k)*v[1]+j*k*v[0])/((i-j)*(i-k))*z for i,j,k,z in ((A,B,s,ha),(B,s,A,hb),(s,A,B,H(s))))
   pivot=(L(s)-ell(s)*H(s))/E(s);assert pivot*fifth(H(Y))+ra*(ell(Y)*H(Y)-L(Y))==0
   fit=[ip(pegs[:3],[w(i)/H(i) for i in pegs[:3]]) for w in (C,L)];fc,fl=[Z(Y)-v(Y)*H(Y) for Z,v in zip((C,L),fit)]
   if fc==0 or fl==0 or pivot==0:continue
   S=fl*C-fc*L;T=fl*fit[0]-fc*fit[1]
   if T.degree()!=2 or any(S(i)==0 or T(i)==0 for i in pegs+[t]):continue
   SS,TT,WW,JJ,g1,g2=[value(a,q) for a in pro];assert prop(S,SS) and prop(T,TT) and S*TT==T*SS
   raw=T*T*L;w=raw+S*ip(pegs,[-raw(i)/S(i) for i in pegs])
   for i in pegs:w=ex(w,x-i)
   j=ex(w(t-x)-w(t),x);assert prop(w,WW) and prop(j,JJ);S=S*(SS.leading_coefficient()/S.leading_coefficient());T=T*(TT.leading_coefficient()/T.leading_coefficient());w=w*(WW.leading_coefficient()/w.leading_coefficient())
   low=ex(w(t-x)-w(t),x);rr=2*S(t-x)*T(t)-(1+2*x-x*x)*S(t)*T(t-x)
   for j,(val,z) in enumerate(((pa.resultant(low),g1[0]),(pa.resultant(rr),g2[0]))):
    if rhos[j] is None and z:rhos[j]=val/z
    if rhos[j] is not None:assert val==rhos[j]*z and rhos[j]!=0
   sample+=1
   if sample==ns:break
  if sample==ns:cnt+=1
  if cnt==nt:break
 assert cnt==nt;print('literal fifth, cardinal ordinary quartic, two new quiet-eighth original gap tests',p,V,'grid',ns,nt,flush=True)
if __name__=='__main__':
 p=12289;v=int(sqrt_mod(2,p))
 for vv in (v,-v):literal(p,vv)
 grid(p)
