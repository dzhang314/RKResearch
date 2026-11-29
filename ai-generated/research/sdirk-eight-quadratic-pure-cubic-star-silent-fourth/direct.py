"""Dense physical clock grids at the second place, then independent fourth elimination."""
from proof import *
from flint import nmod,nmod_mpoly_ctx
def run(mode,rear,p=3001,v=952):
 D=lambda ls:nmod_poly(ls,p);X=D([0,1]);N=lambda v:nmod(v,p);o=N(1);a=N(2+v);b=N(2-v);ha=(a-1)/2;hb=(b-1)/2
 H=(a*b-(a+b+a*b)*X+(1+(a+b)/2)*X*X-X**3/3)/(-4*o/3+2*(a+b)-2*a*b);gg=lambda x,y,z:((b-z)*x+(z-a)*y)/(b-a)
 def qx(f,g):
  q,r=divmod(f,g);assert not r;return q
 def ip(xs,vs):
  q=D([]);pad=D([1])
  for t,rr in zip(xs,vs):q+=pad*((rr-q(t))/pad(t));pad*=X-t
  return q
 ds=(7 if mode=='gap' else 4,10 if rear=='star' else 34,21 if rear=='star' else 49)
 dt=(7 if mode=='gap' else 11,20 if rear=='star' else 72,{'star':{'gap':36,'contact':72},'arithmetic':{'gap':84,'contact':168}}[rear][mode])
 sg=[];row=[]
 for ti in range(2,300):
  t=N(ti)
  S=X**3-3*(t+1)*X*X/2+3*(t+1)**2*X/5-(t+1)**3/20;L=X**4-2*(t+1)*X**3+9*(t+1)**2*X*X/7-2*(t+1)**3*X/7+(t+1)**4/70
  if t in (a,b,-o) or any(S(z)==0 for z in (a,b,t)):continue
  ell=gg(L(a)/ha,L(b)/hb,X);d=qx(L-ell*H,(X-a)*(X-b));yyden=2*o if mode=='gap' else -d[2]/4
  if yyden==0:continue
  xs=[];vals=[]
  for si in range(110):
   s=N(si);nt=3*s-1 if mode=='gap' else (d[1]+d[2]*s)/4;y=nt/yyden;pegs=[a,b,s,t,y];hs=H(s);e2=(s-a)*(s-b);delta=(b-a)*hs*e2;e3=(y-a)*(y-b)*(y-s)
   if not hs or len(set(map(int,pegs)))!=5 or any(S(z)==0 for z in pegs):continue
   T=ip([a,b,s],[S(a)/ha,S(b)/hb,S(s)/hs]);sy=S(y);st=S(t)
   if mode=='gap':
    def ca(h):
     m0=y-1-2*h;m1=y*y/2-y-2*h;m2=y**3/3-y*y-4*h/3
     taps=[(m2-(B+C)*m1+B*C*m0)/((A-B)*(A-C)) for A,B,C in ((a,b,s),(b,s,a),(s,a,b))]
     ps=sum(z*w for z,w in zip(taps,(ha,hb,hs)))
     m0=s-1-2*hs;m1=s*s/2-s-2*hs;al=(b*m0-m1)/(b-a);r=(al*ha+(m0-al)*hb)/e2
     return d(s)*ps-r*(L(y)-ell(y)*h)
    A0,A1=ca(N(0)),ca(o);head=delta*((A1-A0)*sy+A0*T(y))*yyden**3/(e3*e2)
   else:head=delta*(sy-H(y)*T(y))*yyden**2/(e3*e2)
   ns=[a,b,y,t];r3=ip(ns,[-T(z)**2*L(z)/S(z) for z in ns])
   W=T*T*L+S*r3
   for z in ns:W=qx(W,X-z)
   W*=delta**2*st*sy*yyden**4/e2**2
   if rear=='star':
    c=t-1+X;ro=qx(delta*((t-s)*S(c)*T(t)-(2-X*X)*(c-s)*st*T(c)),X-1);no=W(c)
    su=lambda k:k[4]*k[1]**2-k[2]*k[1]*k[3]+k[0]*k[3]**2
    rr=su(ro)/(e2**3*(t-s)*st);ww=su(no)/(st*sy*yyden**3)
   else:
    c=t-X;kk=1+2*X-X*X
    r0=qx(delta*((t-s)*S(c)*T(t)-kk*(c-s)*st*T(c)),X)
    r1=(-2+X+4*X**2-X**3)*qx(r0(2*X)-r0,X)-2*(3*X-2)*(t-s-2*X)*st*delta*T(t-2*X)
    no=W(c);n1=qx(no(2*X)-no,X)
    if r0.degree()!=4 or r1.degree()!=6 or no.degree()!=4 or n1.degree()!=3:continue
    rr=r0.resultant(r1)/(e2**10*(t-s)**2*st**2);ww=no.resultant(n1)/(st**2*(sy*yyden**3)**2*(yyden if mode=='contact' else o))
   vals.append((head,rr,ww));xs.append(s)
   if len(xs)==max(ds)+3:break
  if len(xs)<max(ds)+3:continue
  rr=[]
  for j,n in enumerate(ds):
   f=ip(xs[:n+1],[z[j] for z in vals[:n+1]]);assert all(f(s)==z[j] for s,z in zip(xs,vals));rr.append(f)
  sg.append(t);row.append(rr)
  if len(sg)==max(dt)+3:break
 assert len(sg)==max(dt)+3
 C=nmod_mpoly_ctx.get(('s','t'),p);pol=[]
 for j,(sd,td) in enumerate(zip(ds,dt)):
  dd={}
  for k in range(sd+1):
   f=ip(sg[:td+1],[r[j][k] for r in row[:td+1]]);assert all(f(t)==r[j][k] for t,r in zip(sg,row))
   for h,c in enumerate(f.coeffs()):
    if c:dd[k,h]=int(c)
  pol.append(C.from_dict(dd))
 (n1,n2,h),_=planes(mode,rear);dig=lambda z:z*pow(int(z.leading_coefficient()),-1,p)
 for n,z in zip((n1,n2),pol[1:]):
  rr=pol[0].resultant(z,0);q=D([rr.to_dict().get((0,k),0) for k in range(rr.degrees()[1]+1)]);raw=n/n.leading_coefficient();yy=D([int(c.p)*pow(int(c.q),-1,p) for c in raw.coeffs()])
  assert dig(q)==yy and q.degree()==n.degree()
 print('independent ordinary four-node fit, actual taps and rear ratios: both projections',p,mode,rear,n1.degree(),n2.degree(),flush=True)
if __name__=='__main__':
 for mode,rear in product(('gap','contact'),('star','arithmetic')):run(mode,rear)
