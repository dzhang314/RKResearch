"""Direct ordinary interpolation and arithmetic rear grades at a third prime."""
from sixrigid import *
from flint import nmod
def run(p,V,ns=79,nt=89):
 N=lambda a:nmod(a,p);P=lambda a:M(a,p);x=P([0,1]);o=N(1);A=2+N(V);B=2-N(V);ha=(A-1)/2;hb=(B-1)/2;E=(x-A)*(x-B)
 def ip(xs,vs):
  f=P([]);d=P([1])
  for i,z in zip(xs,vs):f+=d*((z-f(i))/d(i));d*=x-i
  return f
 def qd(a,b):k,z=divmod(a,b);assert not z;return k
 def at(sc,t):return P([sc.get(j,P([]))(t) for j in range(max(sc)+1)])
 def proportional(a,b):return a and b and a*b.leading_coefficient()==b*a.leading_coefficient()
 W,N0=middle();f0,r0,b0,_=early_arith();M0,_,_=sm();rall=[modp(q,p,V) for q in (W,f0,r0,M0,*[early(i)[1] for i in (2,4,5)])];hr=(A*B-(A+B+A*B)*x+(1+(A+B)/2)*x*x-x**3/3)/(-4*o/3+2*(A+B)-2*A*B);sct=0;global_ratio=None
 for si in range(p):
  s=N(si);Y=(3*s-1)/2;H=hr(s);pegs=[A,B,s,Y];den=(s-A)*(s-B)
  if not H or len(set(int(j) for j in pegs))!=4:continue
  m0=s-1-2*H;m1=s*s/2-s-2*H;ra=((B*m0-m1)/(B-A)*ha+(m1-A*m0)/(B-A)*hb)/den
  def fifth(q):
   rr=[Y-1-2*q,Y*Y/2-Y-2*q,Y**3/3-Y*Y-4*q/3];return sum((rr[2]-(b+c)*rr[1]+b*c*rr[0])/((a-b)*(a-c))*h for a,b,c,h in ((A,B,s,ha),(B,s,A,hb),(s,A,B,H)))
  z0=fifth(N(0));e0=fifth(o)-z0;src=[{i:P([f(s) for f in co]) for i,co in q.items()} for q in rall];n=0
  for ti in range(p):
   t=N(ti);U=t+1
   if not U or t in pegs:continue
   C=x**3-3*U*x*x/2+3*U*U*x/5-U**3/20;L=x**4-2*U*x**3+9*U*U*x*x/7-2*U**3*x/7+U**4/70;el=ip([A,B],[L(A)/ha,L(B)/hb]);delta=(L(s)-el(s)*H)/den
   e=delta*e0+ra*el(Y);z=delta*z0-ra*L(Y)
   if not(e and z and delta):continue
   fts=[ip([A,B,s],[Q(A)/ha,Q(B)/hb,Q(s)/H]) for Q in (C,L)];fc,fl=[e*Q(Y)+z*T(Y) for Q,T in zip((C,L),fts)]
   if not fc or not fl:continue
   S=fl*C-fc*L;T=fl*fts[0]-fc*fts[1]
   if T.degree()!=2 or any(not S(i) or not T(i) for i in pegs+[t]):continue
   base=T*T*L;R=ip(pegs,[-base(i)/S(i) for i in pegs]);w0=base+S*R
   for i in pegs:w0=qd(w0,x-i)
   ws,fs,rs,ms,*cuts=[at(h,t) for h in src];assert proportional(w0,ws)
   k=1+2*x-x*x;t1=t-x;t2=t-2*x;rr=-2+x+4*x*x-x**3
   f=qd(w0(t1)*T(t)-k*w0(t)*T(t1),x)
   r=rr*qd(f(2*x)-f,x)-2*(3*x-2)*w0(t)*T(t2);assert proportional(f,fs) and proportional(r,rs)
   responses=[ha,hb,H,-z/e];P3=ip(pegs,responses);M0=S-P3*T
   for i in pegs:M0=qd(M0,x-i)
   assert proportional(M0,ms)
   for zz,wh in zip((A,s,Y),cuts):
    ords=[j for j in pegs if j!=zz]+[t];R=ip(ords,[-base(i)/S(i) for i in ords]);ww=base+S*R
    for i in ords:ww=qd(ww,x-i)
    assert proportional(ww,wh)
   n+=1
   if n==nt:break
  if n==nt:sct+=1
  if sct==ns:break
 assert sct==ns;print('true original arithmetic shared cubic/quintic, actual cubic-sixth and three literal early quartic fits',p,V,ns,nt,flush=True)
if __name__=='__main__':
 p=12289;v=int(sqrt_mod(2,p))
 for i in (v,-v):run(p,i)
