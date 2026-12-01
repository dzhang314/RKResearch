"""Every original Newton root through the common residual rational fields."""
from sources import ff,Q,Z
from math import comb
from fractions import Fraction as Fr
def mrows(F,s,inf):
 dd={}
 for (i,j),a in F.to_dict().items():
  e=(int(-i if inf else i)+int(j)*s);dd.setdefault(e,{})[int(j)]=a
 v=min(dd);rr={e-v:Z([c.get(i,0)for i in range(max(c)+1)])for e,c in dd.items()};return v,rr
def polz(q):
 d=q.to_dict();return q
def trlow(z,m,h):
 q=Q(h);t={}
 for i,pol in sorted(z.items()):
  pp=Q(pol)
  for j in range(m+1):
   if j not in t:
    v=pp%q
    if not v.is_zero():t[j]=i,v
   if j<m:pp=pp.derivative()/(j+1)
  if len(t)==m+1:break
 assert m in t and t[m][0]==0;return t
def cutoff(z,t,h):
 q=Q(h);r={};lim=None
 for i,pp in sorted(z.items()):
  if lim is not None and i>lim:break
  f=Q(pp)
  for k in range(pp.degree()+1):
   y=i+t*k
   if lim is not None and y>lim:break
   v=f%q
   if not v.is_zero():
    if lim is None or y<lim:lim=y;r={}
    if y==lim:r[k]=v
   f=f.derivative()/(k+1)
 assert r;return lim,[r.get(k,Q([]))for k in range(min(r),max(r)+1)]
def edges(C,R):
 for inf in(False,True):
  A=ff.xd(C,inf);B=ff.xd(R,inf);a=ff.ords(A);b=ff.ords(B);tot=Fr(a[max(a)][0]*max(b));allr=0
  for s in ff.slopes(a):
   f=Z(ff.face(a,s,0));g=Z(ff.face(b,s,0));n=f.degree()
   if not n:continue
   v,mc=mrows(C,s,inf);w,mw=mrows(R,s,inf);assert w==ff.val(b,s) and v==ff.val(a,s);allr+=n;tot+=n*w
   for h,m in f.factor()[1]:
    if not(g%h).is_zero():continue
    lo=trlow(mc,m,h);cnt=0
    for t in ff.slopes(lo):
     if t<=0:continue
     l=ff.face(lo,t,Q([]));k=len(l)-1
     if not k:continue
     cost,src=cutoff(mw,t,h);gg=ff.gcdk(l,src,Q(h));assert len(gg)==1;tot+=cost*k*h.degree();cnt+=k;print('rational translated edge',inf,str(s),list(map(int,h)),str(t),k,str(cost),'gcd degree zero',flush=True)
    assert cnt==m
  assert allr==42 and tot==(-38269 if inf else 676);print('full original Newton order',('infinity' if inf else 'origin'),allr,str(tot),flush=True)
