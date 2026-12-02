"""Clear one original order-nine contraction and measure three explicit integral univariate gates."""
from pathlib import Path
from math import lcm,factorial
import sys,json
if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
here=Path(__file__).resolve().parent;sys.path.insert(0,str(here.parent/'sdirk-nine-thirteen-real-upper'))
from readback import load
from base import P,D8,flat
from tower import F,q,pol
from flint import fmpz_poly as ZP,fmpq_poly as QP
def prep():
 B,N,b=load();one=F(1);o=F(0);gam=one/(7*q+2);v=flat([s.scalar(one)for s in B]);w=flat([c.dual(x)for c,x in zip(B,b)])
 for i in range(8):v=[gam*(a+sum((x*y for x,y in zip(row,v)if not(x.is_zero()or y.is_zero())),o))for a,row in zip(v,N)]
 n=factorial(9);assert n*sum((a*b for a,b in zip(w,v)),o)==one
 ww=[[pol(repr(x))for x in a.c]for a in w];vv=[[pol(repr(x))for x in a.c]for a in v];D=ZP(D8)
 mats=[[1,0,0],[0,1,0],[0,0,1],[-4,-3,6],[-24,-22,33]];fs=[];atoms={}
 for r in range(3):
  es=[];ds=[]
  for i,(wp,vp)in enumerate(zip(ww,vv)):
   for a,p in enumerate(wp):
    for c,k in enumerate(vp):
     t=n*mats[a+c][r]
     if not t or p.is_zero()or k.is_zero():continue
     lp,lk=f'w{i}_{a}',f'v{i}_{c}';atoms[lp]=p.numer();atoms[lk]=k.numer();es.append((t,lp,lk));ds.append(int(p.denom()*k.denom()))
  den=lcm(*ds);poly=ZP([-den if r==0 else 0])
  for (t,lp,lk),d in zip(es,ds):poly+=(t*(den//d))*atoms[lp]*atoms[lk]
  quotient,rem=divmod(QP(poly),QP(D));assert not rem;last=int(quotient.denom());quot=quotient.numer();terms=[(last*t*(den//d),lp,lk)for (t,lp,lk),d in zip(es,ds)];cc=-last*den if r==0 else 0;assert poly*last==D*quot;sz=lambda p:sum(abs(int(x))for x in p)
  bound=abs(cc)+sz(D)*sz(quot)+sum(abs(t)*sz(atoms[p])*sz(atoms[k])for t,p,k in terms);nbit=bound.bit_length();base=1<<nbit;left=cc+sum(t*atoms[p](base)*atoms[k](base)for t,p,k in terms);assert left==D(base)*quot(base)
  fs.append((cc,terms,quot,nbit));print(r,'nonzero terms',len(terms),'integer packing bits',nbit,'largest packed product bit count',max((abs(int(atoms[k](base)*atoms[p](base)))).bit_length()for _,p,k in terms))
 return atoms,fs
if __name__=='__main__':prep()
