from projection import *
from flint import fmpq_poly as P
zero=P([]);one=P([1])
def degree22():
 ff,ww,_=planes();A,B,ha,hb,H,D,S,L,F,dd,P2,M,MT,U,Pa,F2,St,Q,J,RR=buildall('arithmetic')
 (a,b,c,d),fac=study();a,b,c,d=map(P,(a,b,c,d));n=P(next(f for f,k in fac if f.degree()==22));dn=22
 if True:
  norm=n/n.leading_coefficient()
  def normp(a):return a%norm
  def iv(a):
   d0,i0,_=(a%norm).xgcd(norm);assert d0==one;return i0
  pp=normp(b);qq=normp(a);print('base orientation',dn,not bool(pp),not bool(qq),flush=True)
  if not pp:pp,qq=normp(d),normp(c)
  assert pp
  v0=normp(-qq*iv(pp));assert normp(v0*v0)==P([2]) and not normp(normp(c)+v0*normp(d));print('exact coefficient orientation',dn,'checked',flush=True)
  def coeff(z):
   dd={}
   for (j,k,t0,ee,w),co in z.to_dict().items():
    q=dd.setdefault((j,k,ee),{});q[t0]=co
   out={}
   for (j,k,ee),ls in dd.items():
    pp=P([ls.get(t,0) for t in range(max(ls)+1)]);val=normp(pp*v0) if ee else normp(pp);out[j,k]=normp(out.get((j,k),zero)+val)
   return out
  def sv(z):
   zz=coeff(z);return [zz.get((0,k),zero) for k in range(z.degrees()[1]+1)]
  def trim(q):
   while q and not q[-1]:q.pop()
   return q
  def mon(q):
   q=trim(q)
   if not q:return []
   r=iv(q[-1]);return [normp(x*r) for x in q]
  def rem(q,f):
   f=mon(list(f));q=trim(list(q))
   while len(q)>=len(f):
    j=len(q)-len(f);c=q[-1]
    for i,b in enumerate(f):q[i+j]=normp(q[i+j]-c*b)
    trim(q)
   return q
  def gc(q,f):
   q,f=trim(q),trim(f)
   while f:q,f=f,rem(q,f)
   return mon(q)
  def yv(z,s0):
   d=coeff(z);ls=[]
   for j in range(z.degrees()[0]+1):
    h=zero
    for k in range(z.degrees()[1],-1,-1):h=normp(h*s0+d.get((j,k),zero))
    ls.append(h)
   return trim(ls)
  if dn==22:
   z=gc(sv(F2),sv(ff));q0=gc(z,sv(ww));print('exact arithmetic F2 common fourth',dn,len(q0)-1,'checked',flush=True);assert len(q0)==2 and not rem(sv(F2),q0);return
