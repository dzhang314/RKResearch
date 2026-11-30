"""Original bounds and reductions of the complete two-diagonal resultant polynomials."""
from front import *
from pathlib import Path
import hashlib,json,sys,sympy
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'sdirk-eight-undetected-five-active-ordinary-fourth-sixth-eighth'))
from receipt import emit,vec
NAME='SDIRK8NineActiveConstantReverseFiniteDiagonal'
def uni(z,idx,p):
 ds=z.to_dict();return nmod_poly([int(ds.get(tuple(i if j==idx else 0 for j in range(3)),0)) for i in range(z.degrees()[idx]+1)],p)
def atg(z,p,gg):
 assert z.degrees()[0]==0;ds=z.to_dict();return nmod_poly([sum(int(c)*pow(gg,j,p) for (a,j,k),c in ds.items() if k==i)%p for i in range(z.degrees()[2]+1)],p)
def matches(fr,re):
 t,f,d,den,num,sl=rear0(fr,re);ff=front0(fr);sing=singular(fr)
 if fr:
  assert all(len({m[-1] for m in q.to_dict()})==1 for q in (t,f,d,den,num,sl,ff,sing))
 for z in (f,d):
  assert (sylbound(t,z,0,1),sylbound(t,z,0,2))==((87,27) if re else (184,58))
  if not re:div(lc(t,0),sl);div(lc(z,0),sl);assert sl.degrees()[1:3]==(6,2)
def walk(p,vv,fr,re):
 t,f,d,den,num,sl=[mod(z,p,vv) for z in rear0(fr,re)];E=mod(front0(fr),p,vv);sing=mod(singular(fr),p,vv);sg=uni(sing,1,p);assert sg.degree()==21 and sg(13)!=0
 A,B,H,D,N,S=[mod(z,p,vv) for z in front(fr)];Eraw=A.resultant(B,0);Ebound=E;assert Eraw.degrees()[1:]==(138,27) and Ebound.degrees()[1:]==(30,11);dds=Eraw.to_dict();rr=mod(bezcub(front(fr)[0],front(fr)[1]),p,vv);assert rr*Eraw.leading_coefficient()==Eraw*rr.leading_coefficient()
 first=[];gates=[]
 for z in (f,d):
  R=t.resultant(z,0)
  if not re:
   R,b=divmod(R,sl);assert not b
  assert R.degrees()[1:]==((87,27) if re else (178,56))
  gcut=uni(R.resultant(E,2),1,p);assert gcut.degree()==(1767 if re else 3638)
  first.append(gcut);Rp,Ep=atg(R,p,13),atg(E,p,13)
  assert (Rp.degree(),Ep.degree(),Rp.gcd(Ep).degree())==(27 if re else 56,11,0);gates.append(vec(Rp,Ep))
 common=first[0].gcd(first[1]);a,b=[f//common for f in first];c,x,y=a.xgcd(b);assert c==1 and a*x+b*y==1 and [a*common,b*common]==first
 assert common.degree()==(1767 if re else (3001 if fr else 2970))
 print('two full leading-preserved diagonal projections',p,vv,fr,re,first[0].degree(),first[1].degree(),common.degree(),'fixed-diagonal fourth/front coprime',Rp.degree(),Ep.degree(),flush=True)
 return gates
def main():
 rec={}
 for fr,re in product((True,False),repeat=2):matches(fr,re)
 assert (1767+3001+21)+2*(1767+2970+21)==14305
 for p,vs in ((30119,(4375,25744)),(30137,(8208,21929))):
  for vv in vs:
   assert sympy.isprime(p) and 2*vv*vv%p==1
   for fr,re in product((True,False),repeat=2):
    for g0,vs in zip('cd',walk(p,vv,fr,re)):
     key=('s' if fr else 'a')+('s' if re else 'a')+g0+'v'+str(vv)+'At'+str(p);rec[key]=(p,vs)
 assert len(rec)==32;emit(ROOT/'receipts.json',json.dumps(rec,sort_keys=True,separators=(',',':'))+'\n')
 t='''module

public import Init

/-! Nine-active constant reverse, coprime generic diagonal projections. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8NineActiveConstantReverseFiniteDiagonal
def base : Nat := 1099511627776
def bounded : Nat → Nat → Nat → Bool
  | 0, _, n => n == 0
  | k+1, l, n => n == 0 || (decide (n % base < l) && bounded k l (n >>> 40))
def gate (p f h u v a : Nat) : Bool :=
  decide (2 ≤ p ∧ 120*(p-1)^2 < base) && bounded 60 p f && bounded 60 p h &&
  bounded 60 p u && bounded 60 p v && bounded 120 ((base-2)/p+1) a && (f*u+h*v == 1+p*a)
'''
 for nm,(p,z) in sorted(rec.items()):
  digits=[]
  for key,row in zip('fhuva',z):
   assert len(row)<=(120 if key=='a' else 60) and all(0<=r<2**40 for r in row);n=sum(a<<(40*i) for i,a in enumerate(row));assert [(n>>(40*i))%2**40 for i in range(len(row))]==row;digits.append(hex(n))
  t+='theorem '+nm+' : gate '+str(p)+' '+' '.join(digits)+' = true := by decide\n';print('nine-live finite-diagonal arithmetic receipt',nm,hashlib.sha256(repr(z).encode()).hexdigest(),flush=True)
 emit(ROOT.parents[1]/'lean/RKCert/ReviewedNative'/(NAME+'.lean'),t+'end RKCert.Portable.'+NAME+'\nend\n')
if __name__=='__main__':main()
