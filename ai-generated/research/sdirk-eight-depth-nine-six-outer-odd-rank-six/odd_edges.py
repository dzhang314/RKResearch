"""All original Newton roots, with exact unique-series continuations at the two coinciding simple tangents."""
from geometry import *
from fractions import Fraction as Fr
ed=SourceFileLoader('oddPreviousNewton',str(R/'sdirk-eight-depth-nine-clock-rank-three/edges.py')).load_module()
def conv(x,y,n,h):
 o=[Q([])for _ in range(n+1)]
 for j,a in enumerate(x):
  for k,b in enumerate(y[:n+1-j]):o[j+k]=(o[j+k]+a*b)%h
 return o
def at(a,x,n,h):
 z=[Q([])]*(n+1);P=[Q([1])]+[Q([])]*n
 for k in range(n+1):
  for l,f in a.items():
   if l>n:continue
   t=Q(f)
   for i in range(k):t=t.derivative()/(i+1)
   d=t%h
   for j in range(n+1-l):z[l+j]=(z[l+j]+P[j]*d)%h
  P=conv(P,x,n,h)
 return z
def simple(a,b,pp):
 h=Q(pp);dd=Q(a[0]).derivative()%h;one,inv,_=dd.xgcd(h);assert one.is_one();a={int(i):t for i,t in a.items()};b={int(i):t for i,t in b.items()};x=[Q([])]*14
 for n in range(1,14):
  t=at(a,x[:n+1],n,h);assert all(z.is_zero()for z in t[:n]);x[n]=(-t[n]*inv)%h;assert all(z.is_zero()for z in at(a,x[:n+1],n,h));y=at(b,x[:n+1],n,h)
  if not y[n].is_zero():assert all(z.is_zero()for z in y[:n]);return n
 raise AssertionError
def edges(C,R0):
 deg=C.degrees()[1]
 for inf in(False,True):
  a=ff.ords(ff.xd(C,inf));b=ff.ords(ff.xd(R0,inf));tot=Fr(a[max(a)][0]*max(b));nr=0;rows=[]
  for s in ff.slopes(a):
   f=Z(ff.face(a,s,0));g=Z(ff.face(b,s,0));n=f.degree()
   if not n:continue
   v,mc=ed.mrows(C,s,inf);w,mw=ed.mrows(R0,s,inf);assert w==ff.val(b,s)and v==ff.val(a,s);nr+=n;tot+=n*w
   for h,m in f.factor()[1]:
    if not(g%h).is_zero():continue
    lo=ed.trlow(mc,m,h);cnt=0
    for t in ff.slopes(lo):
     if t<=0:continue
     l=ff.face(lo,t,Q([]));k=len(l)-1
     if not k:continue
     cost,src=ed.cutoff(mw,t,h);gg=ff.gcdk(l,src,Q(h));extra=False
     if len(gg)!=1:
      assert m==k==1 and inf and s.denominator==1;cost=simple(mc,mw,h);assert (deg,h.degree(),cost)in((48,1,9),(42,4,2));extra=True
     tot+=cost*k*h.degree();cnt+=k;rows.append((str(s),list(map(int,h)),str(t),k,str(cost),extra))
    assert cnt==m
  assert nr==deg and tot=={(42,False):126,(42,True):-23644,(48,False):174,(48,True):-26571}[deg,inf];print('original Newton',deg,'infinity'if inf else'zero','all roots',nr,'order',tot,'translations',rows,flush=True)
