"""Pay only the actual characteristic-zero lost calibration at its original algebraic terminal, with full original multiplicity."""
from star_grid import *
from fibers import NF
from chronology import oldg
from rank_loss import exceptional
from chronology import joint
from modular_receipt import TR,assemble
def divide(E,a,w):
 out=[Qq([])]*(len(a)-1);z=a[-1]
 for i in reversed(range(1,len(a))):
  out[i-1]=z;z=(a[i-1]+E.mul(z,w))%E.n
 assert not z;return E.tr(out)
from flint import fmpq_poly as Qq
@lru_cache(None)
def fibers():
 (F,A,B),gs=planes();_,G=run();_,_,ex=exceptional();out=[]
 assert sorted((f.degree(),m) for f,m in G.factor()[1])==[(2,6),(3,24),(12,18),(30,3),(30,12)]
 for n,m in G.factor()[1]:
  E=NF(n);r=lambda z:E.tr([h%E.n for h in oldg(z,n)]);guard=dict(gs)
  if n.degree()==3:assert not r(guard['H4']);continue
  par=[r(z) for z in (F,A,B)];ff=par[0]
  if n.degree()==2:assert len(ff)==24
  else:
   assert len(ff)==25;tk=next(w for n0,w,j in ex if Qq(n0)/n0.leading_coefficient()==E.n)
   pp=r(guard['FC']);_v=divide(E,pp,tk)
   pow0={3:1,12:2,18:3}[m]
   for i in range(pow0):ff=divide(E,ff,tk)
   print('removed only exact original t-root exponents from physical W(t), where F_C vanishes identically',n.degree(),m,pow0,len(ff)-1,flush=True)
  ff=E.mon(ff);out.append((n,m,ff,*par[1:]))
 return out
def rows(p):
 cv=lambda q:M([int(c.p)*pow(int(c.q),-1,p)%p for c in Qq(q).coeffs()],p)
 for n,m,w,a,b in fibers():
  h=cv(n);h=h/h.leading_coefficient();assert h.degree()==n.degree() and h.gcd(h.derivative()).degree()==0;qr=[list(map(cv,l)) for l in (w,a,b)];lift=[]
  for sf,e in h.factor()[1]:
   K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)([int(v) for v in sf.coeffs()]));C=fq_default_poly_ctx(K);rd=lambda x:C([K(list(map(int,(i%sf).coeffs()))) for i in x]);q,f,g=map(rd,qr);assert q.degree()==len(w)-1 and q.leading_coefficient()==1 and q.gcd(f).gcd(g).degree()==0
   lift.append((sf,joint(K,q,[f,g],p)))
  assemble(p,h,lift,'regular'+str(n.degree())+'M'+str(m),'wholeTerminal')
if __name__=='__main__':
 for p in (65537,65521):rows(p)
