#!/usr/bin/env python3
from pathlib import Path
from importlib.util import spec_from_file_location,module_from_spec
from functools import reduce
import flint
p=65537;P=lambda v:flint.nmod_poly(v,p);base=Path(__file__).resolve().parent.parent
ss=spec_from_file_location('residue',base/'erk12-late-surplus-two-three-prime-65537-obstruction'/'check.py');old=module_from_spec(ss);ss.loader.exec_module(old)
C=flint.fmpz_mpoly_ctx.get(('z','r','t','x'),'lex');z,r,t,x=C.gens();d={k:C.from_dict(q) for k,q in old.raw.items()};point=(6,187,1004,230)
def primitive(q):
 return q//q.content()
def signedfactors(q):
 fs=primitive(q).factor()[1];return sorted(fs,key=lambda v:(v[0].degrees(),v[1],str(v[0].leading_coefficient())))
def pick(q,j,want,low):
 fs=signedfactors(q);nz=[(f,e) for f,e in fs if f.degrees()[j]>0];gv=lambda f:int(f(*point))%1009
 assert sorted([(int(f.degrees()[0]),int(f.degrees()[j]),int(e),gv(f)) for f,e in nz])==sorted(low)
 prim=[f for f,e in nz if gv(f)==0];assert len(prim)==1;out=prim[0]
 assert (int(out.degrees()[0]),int(out.degrees()[j]))==want;return out
T=pick(d['fr'].resultant(d['R3'],'r'),2,(81,85),[(26,10,1,704),(3,5,6,37),(81,85,1,0)])
factors=signedfactors(d['fr'].resultant(d['Zq'],'t'));real=[u for u,e in factors if u.degrees()[3]>0];assert len(real)==1 and real[0].degrees()==(30,20,0,15)
X=pick(d['A'].resultant(real[0],'r'),3,(175,85),[(0,1,5,230),(3,2,5,908),(175,85,1,0)])
print('primitive projection bidegrees in z and r,t,x: (135,85), (81,85), (175,85); alternate nonvertical factors excluded at the simple 1009 place')
def trf(q):return {tuple(map(int,k)):int(v) for k,v in q.to_dict().items()}
def sq(q):
 assert q and q.degree()<p
 return q//q.gcd(q.derivative())
def prepare(poly,i,maxd,j,k):
 bins={}
 for key,val in poly.items():
  if key[i]==maxd:bins.setdefault((key[j],key[k]),{})[key[0]]=val%p
 return {(yy,xx):P([a.get(i,0) for i in range(1+max(a))]) for (yy,xx),a in bins.items()}
def clock(poly,i,expected):
 b={}
 for key,c in poly.items():b.setdefault(key[i],{})[key[0]]=c%p
 coeff={n:P([a.get(k,0) for k in range(1+max(a))]) for n,a in b.items()}
 assert reduce(lambda a,b:a.gcd(b),coeff.values()).degree()==0
 assert max(a.degree() for a in coeff.values())==expected and max(coeff)==85
 return sq(coeff[85])
def full_zero_sections():
 # The linked full image certificate identifies the lcm of the denominators of the three
 # shifts as the denominator of the full monic characteristic polynomial. Recompute the
 # same three rational fractions on the same ordered 7,500 regular-fibre subset.
 pts=[];rows=[]
 for v in range(7,13007):
  try:row=old.calc(v)
  except old.nonregular:continue
  pts.append(v);rows.append(row)
  if len(pts)==7500:break
 assert len(pts)==7500;A=old.Prod(pts);ends=[]
 for ix in (0,1):
  cand=[]
  for shift in [0,1,2]:
   ys=[]
   for row in rows:
    w=1
    for co in row[ix*85:(ix+1)*85]:w=(w*shift+co)%p
    ys.append(w)
   n,den=old.reconstruct(A.interpolate(ys),A.top,3749);assert n is not None;cand.append((n,den))
  g=reduce(lambda a,b:a*b//a.gcd(b),[v for _,v in cand],P([1]));assert g.degree()==[1776,1806][ix]
  ends.append(cand[0][0]*(g//cand[0][1]))
 w=ends[0].gcd(ends[1]);assert w.degree()==1890 and sq(w).degree()==251;return sq(w)
class Spl(Exception):pass
def run(h,ps):
 K=flint.fq_default_ctx(modulus=flint.fmpz_mod_poly_ctx(p)(list(map(int,h))),fq_type='FQ_NMOD');R=flint.fq_default_poly_ctx(K);one=R([K.one()]);zero=R([]);g=R([]);data=[]
 for q in ps:
  co={}
  for (y,x),w in q.items():co.setdefault(x,{})[y]=K(list(map(int,w%h)))
  a=[R([co[ix].get(j,K.zero()) for j in range(1+max(co[ix]))]) if ix in co else zero for ix in range(1+max(co))];data.append(a)
  aa=a.copy()
  while aa and not aa[-1]:aa.pop()
  if len(aa)==1:g=g.gcd(aa[0])
 if not g: raise AssertionError('no monic finite projection')
 g=g//g.gcd(g.derivative());pending=[g];res=[]
 def trim(a):
  while a and not a[-1]:a.pop()
  return a
 while pending:
  m=pending.pop()
  if m.degree()<1:continue
  def mon(a):
   gg,inv,b=a[-1].xgcd(m)
   if gg.degree()>0:
    assert gg.degree()<m.degree();raise Spl(gg)
   return [v*inv/gg[0]%m for v in a[:-1]]+[one]
  def gcd(a,b):
   while b:
    b=mon(b);aa=a.copy()
    while len(aa)>=len(b):
     v=aa[-1];k=len(aa)-len(b)
     for j,r in enumerate(b[:-1]):aa[k+j]-=v*r%m
     aa.pop();trim(aa)
    a,b=b,aa
   return mon(a)
  try:
   b=[]
   for a in data:
    a=trim([v%m for v in a]);b=gcd(b,a) if a else b
    if len(b)==1:break
   if len(b)!=1:res.append((m.degree(),len(b)-1))
  except Spl as ex:
   mm=ex.args[0];pending.extend([mm,m//mm])
 return g.degree(),res


def main():
 ll=[trf(f) for f in [d['M'],T,X]];poles=[clock(f,i,n) for i,(f,n) in enumerate(zip(ll,[135,81,175]),1)]
 assert [f.degree() for f in poles]==[82,18,170]
 assert all(poles[j].gcd(poles[i]).degree()==0 for i in range(3) for j in range(i))
 print('no projective vertical fibre over 65537 (including z=infinity); pairwise-disjoint finite one-pole loci have degrees 82,18,170')
 uv=[C.from_dict({(i,j,4-k,xx):v for (i,j,tt,xx),v in q.items()}) for k,q in enumerate(old.Uraw)]
 # Reconstruct integer moment rows, not just the already-reduced coefficients.
 from math import factorial,lcm
 from fractions import Fraction
 m=[[Fraction(factorial(i)*factorial(j),factorial(i+j+1)*v) for i in range(2,7)] for j,v in zip(range(2,6),[1,3,8,20])];lam=lcm(*(w.denominator for a in m for w in a));h=[sum([int(lam*w)*vv for w,vv in zip(a,uv)],C.constant(0)) for a in m];a,b,c,e=h;qs=[a*c-b*b,a*e-b*c,b*e-c*c];g,rem=divmod(-qs[0]+8*qs[1]-88*qs[2],t*t);assert not rem
 h,rem=divmod(-3*qs[0]+19*qs[1]-154*qs[2],t);assert not rem
 pols=[trf(d[k]) for k in ['A','fr','Zq','R3']]+ll+[trf(f) for f in [g,h,*qs]]
 allowed=[]
 for i,f in enumerate(poles,1):
  j,k=[v for v in [1,2,3] if v!=i]
  subset=[prepare(q,i,max(w[i] for w in q),j,k) for q in pols];tset=P([1]);report=[]
  for mod,e in f.factor()[1]:
   rdeg,ans=run(mod,subset);report.append((mod.degree(),bool(ans)))
   if ans:tset*=mod
  allowed.append(tset);assert tset.degree()==[2,18,0][i-1]
  print('pole in',('r','t','x')[i-1],': residue-field degrees and nonempty necessary two-clock fibres',sorted(report))
 assert allowed[0]==P([24772,1])*P([40760,1])
 z0=full_zero_sections();new=reduce(lambda a,b:a*b//a.gcd(b),allowed,z0)
 assert [z0.gcd(w).degree() for w in allowed]==[2,1,0] and new.degree()==268 and z0.gcd(allowed[1])==P([0,1])
 print('251 finite integral-image roots; both r-pole residues and exactly one t-pole residue overlap; 268 finite z reductions, 269 projective candidates')
if __name__=='__main__':main()
