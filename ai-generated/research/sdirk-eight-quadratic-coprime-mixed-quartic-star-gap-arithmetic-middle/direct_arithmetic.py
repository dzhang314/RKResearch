"""Direct ordinary interpolation and arithmetic rear grades at a third prime."""
from arithmetic import *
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
 W,N0=middle();rall=[modp(q,p,V) for q in (W,*geom())];hr=(A*B-(A+B+A*B)*x+(1+(A+B)/2)*x*x-x**3/3)/(-4*o/3+2*(A+B)-2*A*B);sct=0;global_ratio=None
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
   f=q=rr=None;j0=qd(w0(t-x)-w0(t),x);j1=qd(j0(2*x)-j0,x);a,b,c,d=[j0[i] for i in (3,2,1,0)];Hinv=343*a*a*d*d-182*a*b*c*d+36*a*c**3+36*b**3*d-8*b*b*c*c;assert N(j0.resultant(j1))==a*Hinv
   k=1+2*x-x*x;r=-2+x+4*x*x-x**3;j=2+3*x-12*x*x+4*x**3;oc=t-x;od=t-2*x;u0=qd(r*S(od)*T(oc)*T(t)+2*j*S(oc)*T(od)*T(t)-k*j*S(t)*T(oc)*T(od),x*x)
   ws,Ns,Is,Js,J2s,Bs=[at(h,t) for h in src];assert proportional(w0,ws) and proportional(j0,Js) and proportional(j1,J2s) and proportional(u0,Bs)
   aa,bb,cc,dd=[Js[i] for i in (3,2,1,0)];qi=343*aa**2*dd**2-182*aa*bb*cc*dd+36*aa*cc**3+36*bb**3*dd-8*bb**2*cc**2
   if qi and global_ratio is None:global_ratio=Is[0]/qi;assert global_ratio
   if global_ratio is not None:assert global_ratio*qi==Is[0]
   n+=1
   if n==nt:break
  if n==nt:sct+=1
  if sct==ns:break
 assert sct==ns;print('literal true four-peg arithmetic quartic, ratio invariant and independent second profile',p,V,ns,nt,flush=True)
def grid(p):
 F,I0,*_=geom();z=proj(F,I0,'arithMiddle');A,B=map(dz,(F,I0));m,n=len(A)-1,len(B)-1;N=max(a.degree() for a in A)*n+max(b.degree() for b in B)*m;pc=lambda f:M([int(i) for i in f.coeffs()],p);aa,bb=[[pc(w) for w in q] for q in (A,B)];zz=pc(z);assert zz.degree()==3170;rho=None
 for j in range(N+2):
  a,b=[M([q(j) for q in xs],p) for xs in (aa,bb)];y=ures(a,b,m,n)
  if rho is None and zz(j):rho=y/zz(j);assert rho
  if rho is not None:assert rho*zz(j)==y
 print('true fixed-grade independent arithmetic fourth grid',p,N+2,zz.degree(),flush=True)
if __name__=='__main__':
 p=12289;v=int(sqrt_mod(2,p))
 for i in (v,-v):run(p,i)
 grid(p)
