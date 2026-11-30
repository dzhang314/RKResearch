"""Lift original field Bezout identities to exact integral multivariate polynomial identities, verify their signed Kronecker images."""
from repeated import *
from receipt import emit
from math import lcm
import json
ROOT=Path(__file__).resolve().parent;NAME='SDIRK8UndetectedLastFiveFourSilentAmplitudes'
def integers(f):
 v=f.to_dict();d=lcm(*(int(q.q) for q in v.values()));out=[]
 for (i,u,g,r,s,y),q in v.items():
  assert u==r==y==0 and i<4 and s<5 and g<8;k=i+4*s+20*g
  while len(out)<=k:out.append(0)
  out[k]=int(q.p)*(d//int(q.q))
 return d,out
def main():
 receipts={}
 def emit_unit(fr,n,V,a,b,u,v):
  rem=u*a+v*b-1;H=V.hs;T=TMY;QH=zY;QT=zY
  while rem and rem.degrees()[4]>=3:
   k=rem.degrees()[4]-3;c=cz(rem,4,k+3)*ss**k;QH+=c;rem-=c*H;q,rem=divmod(rem,T);QT+=q
  q,rem=divmod(rem,T);QT+=q;assert not rem and u*a+v*b-QH*H-QT*T==1
  pairs=((a,u),(b,v),(H,QH),(T,QT));zz=[];divs=[]
  for f,F in pairs:
   for t in (f,F):assert not t or (t.degrees()[0]<4 and t.degrees()[4]<5 and t.degrees()[2]<8)
   if f and F:assert all(f.degrees()[j]+F.degrees()[j]<l for j,l in ((0,4),(4,5),(2,8)))
   af,cf=integers(f);aF,cF=integers(F);divs.append(af*aF);zz.append((cf,cF))
  c=lcm(*divs);arr=[]
  for (a0,b0),d0 in zip(zz,divs):arr.extend([a0,[i*(c//d0) for i in b0]])
  norm=lambda a:sum(abs(x) for x in a);M=c+sum(norm(a)*norm(b) for a,b in zip(arr[::2],arr[1::2]));B=2*M+1;e=lambda a:sum(j*B**i for i,j in enumerate(a));assert c>0 and e(arr[0])*e(arr[1])+e(arr[2])*e(arr[3])-e(arr[4])*e(arr[5])-e(arr[6])*e(arr[7])==c;key=fr+n.capitalize();receipts[key]=(c,arr);print('exact integer lifted signed triple-variable identity',key,'constant bits',c.bit_length(),'coefficient-norm-bound bits',M.bit_length(),flush=True)
 for fr in ('star','arithmetic'):irreducible(fr);repeats(fr,emit_unit)
 emit(ROOT/'receipts.json',json.dumps(receipts,sort_keys=True,separators=(',',':'))+'\n')
 text='''module

public import Init

/-! Polynomial certificates for the true repeated-fifth lemma over the original characteristic-zero head field. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8UndetectedLastFiveFourSilentAmplitudes
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem oneExtraCannotCoverTwo {ι : Type} {x y e : ι} (different : x ≠ y)
    (atFirst : e = x) (atSecond : e = y) : False :=
  different (atFirst.symm.trans atSecond)

def norm (x : List Int) : Nat := x.foldl (fun s z => s + z.natAbs) 0
def pack (B : Int) (x : List Int) : Int := x.foldr (fun c p => c + B*p) 0
def gate (n : Nat) (a u b v h q t d : List Int) : Bool :=
  let M := n + norm a*norm u + norm b*norm v + norm h*norm q + norm t*norm d
  let B : Int := ↑(2*M+1)
  decide (0 < n) && [a,u,b,v,h,q,t,d].all (fun f => decide (f.length ≤ 160)) &&
  (pack B a * pack B u + pack B b * pack B v - pack B h * pack B q - pack B t * pack B d == (n : Int))
'''
 for key,(c,arr) in sorted(receipts.items()):
  for ch,ls in zip('aubvhqtd',arr):text+='def '+key+ch+' : List Int := '+str(ls)+'\n'
  text+='theorem '+key+' : gate '+str(c)+' '+' '.join(key+ch for ch in 'aubvhqtd')+' = true := by decide\n'
 text+='end RKCert.Portable.'+NAME+'\nend\n';emit(ROOT.parents[1]/'lean/RKCert/ReviewedNative'/(NAME+'.lean'),text)
if __name__=='__main__':main()
