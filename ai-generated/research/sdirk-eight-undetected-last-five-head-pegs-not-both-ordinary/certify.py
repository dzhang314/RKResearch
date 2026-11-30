from head import *
from receipt import emit,vec
from flint import nmod_poly
from math import lcm
from hashlib import sha256
import json
NAME='SDIRK8UndetectedLastFiveNotBothHeadMatches'
def quad(a):
 a=rd(a);assert all(not any(e[1:]) for e in a.to_dict());return [a.to_dict().get((0,0,0,0,0,0),Q(0)),a.to_dict().get((1,0,0,0,0,0),Q(0))/2] # delta=2v, delta^2=2
def pairs(qs):
 d=lcm(*(int(j.q) for t in qs for j in t));return d,[[int(j.p)*(d//int(j.q)) for j in t] for t in qs]
def residue(a,p,v):
 w=nmod_poly([],p);x=nmod_poly([0,1],p)
 for (i,u,j,r,s,y),c in a.to_dict().items():assert u==r==s==y==0;w+=int(c.p)*pow(int(c.q),-1,p)*pow(v,i,p)*x**j
 return w
def main():
 rec={};tdata={};p=20353
 for fr,re in itertools.product(('star','arithmetic'),repeat=2):
  count=0
  for i,j in itertools.permutations(range(6,11),2):
   mode,hh,other=one(fr,re,i,j);key=fr+re.capitalize();count+=1
   if mode=='det':
    kap,V,u=other;d,mat=pairs([quad(x) for row in V for x in row]);d,u=pairs([quad(u)]);is_ex=(fr,re,i,j)==('arithmetic','arithmetic',9,10);assert bool(hh) or is_ex;tdata[key+'At'+str(i)+'And'+str(j)]=(mat,[*u[0],d],is_ex);print('exact rear three-site determinant or exceptional k=0',fr,re,i,j,str(hh),str(kap),flush=True);continue
   # Equal patterns differing only by the two interchangeable outside labels have exactly the same necessary equations.
   k=('BothOutside' if max(i,j)<=7 else ('AOutsideB'+str(j) if i<=7 else 'BOutsideA'+str(i)));print('original gamma unit gcd',fr,re,i,j,hh.degrees()[2],flush=True)
   for v in (2922,17431):
    H=residue(hh,p,v);qs=[residue(q,p,v) for q in other];c=qs[0]
    for f in qs[1:]:c=c.gcd(f)
    assert H.degree()==hh.degrees()[2];entry=(p,vec(H,c));name=key+k+'V'+str(v)
    if name in rec:assert rec[name]==entry
    rec[name]=entry
  assert count==20
 assert len(rec)==56 and len(tdata)==24;emit(ROOT/'receipts.json',json.dumps([rec,tdata],sort_keys=True,separators=(',',':'))+'\n')
 txt='''module

public import Init

/-! Both fixed early silent clocks cannot be occupied by the five ordinary sites. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8UndetectedLastFiveNotBothHeadMatches
set_option maxRecDepth 40000
set_option maxHeartbeats 0
abbrev Q2 := Int × Int
def add (a b : Q2) : Q2 := (a.1+b.1,a.2+b.2)
def neg (a : Q2) : Q2 := (-a.1,-a.2)
def mul (a b : Q2) : Q2 := (a.1*b.1+2*a.2*b.2,a.1*b.2+a.2*b.1)
def sub (a b : Q2) : Q2 := add a (neg b)
def tailGate (m : List Q2) (u : Q2) (d : Int) (ex : Bool) : Bool :=
  match m with
  | [a,b,c,e,f,g,h,i,j] =>
    let z := add (sub (mul a (sub (mul f j) (mul g i))) (mul b (sub (mul e j) (mul g h))))
      (mul c (sub (mul e i) (mul f h)))
    let k := sub (add (d*d,0) (mul (2*d,0) u)) (mul u u)
    decide (0 < d) && if ex then (z==(0,0) && k==(0,0)) else !(z==(0,0))
  | _ => false
def base : Nat := 1099511627776
def bounded : Nat → Nat → Nat → Bool
  | 0, _, n => n == 0
  | k+1, l, n => if n == 0 then true else decide (n % base < l) && bounded k l (n >>> 40)
def gate (p f h u v a : Nat) : Bool :=
  decide (2 ≤ p ∧ 100*(p-1)^2 < base) &&
  bounded 50 p f && bounded 50 p h && bounded 50 p u && bounded 50 p v &&
  bounded 100 ((base-2)/p+1) a && (f*u+h*v == 1+p*a)
'''
 for key,(p,ls) in sorted(rec.items()):
  for n,a in zip('fhuva',ls):
   assert len(a)<=(100 if n=='a' else 50);txt+='def '+key+n+' : Nat := '+hex(sum(q<<(40*i) for i,q in enumerate(a)))+'\n'
  txt+='theorem '+key+' : gate '+str(p)+' '+' '.join(key+n for n in 'fhuva')+' = true := by decide\n'
 for k,(a,(q,b,d),ex) in sorted(tdata.items()):
  mat='['+','.join('('+str(j)+','+str(z)+')' for j,z in a)+']';txt+='theorem '+k+' : tailGate '+mat+' ('+str(q)+','+str(b)+') '+str(d)+' '+str(ex).lower()+' = true := by decide\n'
 txt+='end RKCert.Portable.'+NAME+'\nend\n';emit(ROOT.parents[1]/'lean/RKCert/ReviewedNative'/(NAME+'.lean'),txt)
if __name__=='__main__':main()
