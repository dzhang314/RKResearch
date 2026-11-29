"""Literal numerical stage reconstruction, independent of the symbolic cubic/ordinary corrections."""
from chronology import *
from sympy import sqrt_mod
from flint import nmod
def go(p,V,ns=58,nt=77):
 N=lambda a:nmod(a,p);P=lambda a:M(a,p);x=P([0,1]);o=N(1);A=2+N(V);B=2-N(V);ha=(A-1)/2;hb=(B-1)/2;E=(x-A)*(x-B)
 def ip(xs,vs):
  f=P([]);d=P([1])
  for i,z in zip(xs,vs):f+=d*((z-f(i))/d(i));d*=x-i
  return f
 def ex(a,b):q,r=divmod(a,b);assert not r;return q
 def sub(q,s):return {i:P([a(s) for a in co]) for i,co in q.items()}
 def ht(q,t):return P([q.get(j,P([]))(t) for j in range(1+max(q))])
 def same(a,b):return a and b and a*b.leading_coefficient()==b*a.leading_coefficient()
 src=[modp(q,p,V) for q in (early(4)[1],early(4)[2],sixth(),*mirror(4)[:2])]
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
   w=nod(pegs);ws=nod([A,B,Y,t]);f=ex(w(t-x)*T(t)-(1+2*x-x*x)*w(t)*T(t-x),x)
   ww,ff,q6,h0,q0=[ht(q,t) for q in ss]
   if q6.degree()!=2 or not w(t):continue
   assert same(ws,ww) and same(f,ff);k=ww(t-1+x);p0=ff(1+x);assert p0[3]*p0[0]-p0[2]*p0[1]==h0[0] and p0[3]*k[1]-p0[1]*k[3]==q0[0]
   sample=0;scale=None
   for xi in range(40):
    X=N(xi)
    if X in pegs or not T(X):continue
    hX=S(X)/T(X);K=(L(X)-ell(X)*hX)/delta;ax=hX+ra*K;tx=tell(X)*hX+rt*K
    mm=[X-1-2*hX,X*X/2-X-2*hX,X**3/3-X*X-4*hX/3,X**4/4+tx-X**3-2*hX];webs=[sum(q[j]*mm[j] for j in range(4)) for q in cards];v0=(ax-hX-sum(w*c for w,c in zip(webs,(ha,hb,H,-z/e))))*T(X)/P4(X)
    if scale is None and q6(X):scale=v0/q6(X);assert scale
    if scale is not None:assert v0==scale*q6(X)
    sample+=1
    if sample==9:break
   assert sample==9 and scale;cnt+=1
   if cnt==nt:break
  if cnt==nt:i0+=1
  if i0==ns:break
 assert i0==ns;print('independent literal fifth, ordinary quartic, cubic, parity and sixth predecessor values',p,V,ns,nt,9,flush=True)
def outer(case,p):
 F,Q=(mirror(4)[:2] if case=='fourth' else universal()[:2]);a,b=map(dz,(F,Q));m,n=len(a)-1,len(b)-1;D=max(x.degree() for x in a)*n+max(x.degree() for x in b)*m;P=proj(F,Q,case);target=M([int(x) for x in P.coeffs()],p);AA,BB=[[M([int(z) for z in x.coeffs()],p) for x in q] for q in (a,b)]
 assert target.degree()==P.degree() and D+2<p;scale=None
 for j in range(D+2):
  u,v=[M([q(j) for q in rr],p) for rr in (AA,BB)];du,dv=u.degree(),v.degree()
  if not u or not v or (du<m and dv<n):z=0
  elif du<m:z=(-1)**(n*(m-du))*v.leading_coefficient()**(m-du)*u.resultant(v)
  else:z=u.leading_coefficient()**(n-dv)*u.resultant(v)
  if scale is None and target(j):scale=z/target(j);assert scale
  if scale is not None:assert z==scale*target(j)
 assert scale;print('complete independent undivided outer evaluation grid',case,p,D+2,target.degree(),flush=True)
if __name__=='__main__':
 p=12289;v=int(sqrt_mod(2,p))
 for k in (v,-v):go(p,k)
 if os.environ.get('RK8_DIRECT_OUTER','1')!='0':outer(os.environ.get('RK8_CASE','fourth'),p)
