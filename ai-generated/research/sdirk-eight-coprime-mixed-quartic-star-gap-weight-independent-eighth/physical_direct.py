"""Literal numerical stage reconstruction, independent of the symbolic cubic/ordinary corrections."""
from star_grid import *
from projectors import modp,dz,ures
from sympy import sqrt_mod
from flint import nmod
def go(p,V,ns=31,nt=33):
 N=lambda a:nmod(a,p);P=lambda a:M(a,p);x=P([0,1]);o=N(1);A=2+N(V);B=2-N(V);ha=(A-1)/2;hb=(B-1)/2;E=(x-A)*(x-B)
 def ip(xs,vs):
  f=P([]);d=P([1])
  for i,z in zip(xs,vs):f+=d*((z-f(i))/d(i));d*=x-i
  return f
 def ex(a,b):q,r=divmod(a,b);assert not r;return q
 def sub(q,s):return {i:P([a(s) for a in co]) for i,co in q.items()}
 def ht(q,t):return P([q.get(j,P([]))(t) for j in range(1+max(q))])
 def same(a,b):return a and b and a*b.leading_coefficient()==b*a.leading_coefficient()
 data=head();W0,N0=middle();S0,T0=data[14:16];pl,_=planes();src=[modp(q,p,V) for q in (S0,T0,W0,*pl)];rhos=[None]*3;phi=x**3-4*x*x-x+2
 HF=(A*B-(A+B+A*B)*x+(1+(A+B)/2)*x*x-x**3/3)/(-4*o/3+2*(A+B)-2*A*B);tell=ip([A,B],[(A**3+A-1-A**4/4)/ha,(B**3+B-1-B**4/4)/hb]);i0=0
 for si in range(p):
  s=N(si);Y=(3*s-1)/2;H=HF(s);pegs=[A,B,s,Y]
  if not H or len(set(int(a) for a in pegs))!=4:continue
  m0=s-1-2*H;m1=s*s/2-s-2*H;ka=(B*m0-m1)/(B-A);kb=m0-ka;ra=(ka*ha+kb*hb)/E(s);rt=(2*H+s**3+ka*A**3+kb*B**3-s**4/4-tell(s)*H)/E(s)
  def trial(a):
   m0=Y-1-2*a;m1=Y*Y/2-Y-2*a;m2=Y**3/3-Y*Y-4*a/3
   webs=[(m2-(b+c)*m1+b*c*m0)/((d-b)*(d-c)) for d,b,c in ((A,B,s),(B,s,A),(s,A,B))];return sum(z*h for z,h in zip(webs,(ha,hb,H)))
  z0=trial(N(0));a0=trial(o)-z0;ss=[sub(q,s) for q in src];cnt=0
  P4=(x-A)*(x-B)*(x-s)*(x-Y);cards=[ex(P4,x-j) for j in pegs];cards=[q/q(j) for q,j in zip(cards,pegs)]
  for ti in range(p):
   t=N(ti);h=t+1
   if not h or t in pegs:continue
   L=x**4-2*h*x**3+9*h*h*x*x/7-2*h**3*x/7+h**4/70;C=x**3-3*h*x*x/2+3*h*h*x/5-h**3/20;ell=ip([A,B],[L(A)/ha,L(B)/hb]);delta=(L(s)-ell(s)*H)/E(s);z=delta*z0-ra*L(Y);e=delta*a0+ra*ell(Y)
   if not(e and z and delta):continue
   fits=[ip([A,B,s],[q(A)/ha,q(B)/hb,q(s)/H]) for q in (C,L)];fc,fl=[e*q(Y)+z*u(Y) for q,u in zip((C,L),fits)]
   if not fc or not fl:continue
   S=fl*C-fc*L;T=fl*fits[0]-fc*fits[1];base=T*T*L
   if T.degree()!=2 or any(not S(i) for i in [*pegs,t]) or not T(t):continue
   def nod(nodes):
    q=base+S*ip(nodes,[-base(j)/S(j) for j in nodes])
    for j in nodes:q=ex(q,x-j)
    return q
   w=nod(pegs);ss0,tt0,ww,f0,g1,g2=[ht(q,t) for q in ss]
   if ww.degree()!=4 or not w.leading_coefficient():continue
   assert same(w,ww) and same(S,ss0) and same(T,tt0)
   w*=ww.leading_coefficient()/w.leading_coefficient();S*=ss0.leading_coefficient()/S.leading_coefficient();T*=tt0.leading_coefficient()/T.leading_coefficient()
   fk=ex(w(t-x)-w(t),x);h0=2*S(t-x)*T(t)-(1+2*x-x*x)*S(t)*T(t-x)
   for j,(val,q0) in enumerate(((w(t),f0[0]),(phi.resultant(fk),g1[0]),(phi.resultant(h0)/(H**3*E(s)**3),g2[0]))):
    if rhos[j] is None and q0!=0:rhos[j]=val/q0;assert rhos[j]!=0
    if rhos[j] is not None:assert val==rhos[j]*q0
   cnt+=1
   if cnt==nt:break
  if cnt==nt:i0+=1
  if i0==ns:break
 assert i0==ns and all(z is not None for z in rhos);print('direct actual fifth, four ordinary heads and three corrected quiet-eighth planes',p,V,ns,nt,flush=True)
def outer(p):
 (F,A,B),_=planes();rs,G=run()
 for Q,R in zip((A,B),rs):
  a,b=map(dz,(F,Q));m,n=len(a)-1,len(b)-1;D=max(x.degree() for x in a)*n+max(x.degree() for x in b)*m;target=M([int(x) for x in R.coeffs()],p);AA,BB=[[M([int(z) for z in x.coeffs()],p) for x in q] for q in (a,b)]
  assert target.degree()==R.degree() and D+2<p;scale=None
  for j in range(D+2):
   u,v=[M([q(j) for q in rr],p) for rr in (AA,BB)];z=ures(u,v,m,n)
   if scale is None and target(j)!=0:scale=z/target(j);assert scale!=0
   if scale is not None:assert z==scale*target(j)
  print('independent complete fixed-grade outer grid',p,D+2,target.degree(),flush=True)
if __name__=='__main__':
 p=12289;v=int(sqrt_mod(2,p))
 for k in (v,-v):go(p,k)
 outer(p)
