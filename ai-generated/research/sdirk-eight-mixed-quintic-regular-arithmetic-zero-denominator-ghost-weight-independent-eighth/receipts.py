"""Carry-free small finite-polynomial certificates; one source pair per physical fiber."""
from pathlib import Path
from hashlib import sha256
import json
here=Path(__file__).resolve().parent;TR={};NAME='SDIRK8GenuineMixedQuinticArithmeticGhost180'
def keep(n,p,f,h):
 from flint import fmpz_poly as Z
 h=h%f;o,u,v=f.xgcd(h);assert o==1 and f*u+h*v==1;rows=[list(map(int,z.coeffs())) for z in (f,h,u,v)];a=Z(rows[0])*Z(rows[2])+Z(rows[1])*Z(rows[3])-1;assert all(int(x)>=0 and int(x)%p==0 for x in a.coeffs());rows.append([int(x)//p for x in a.coeffs()]);TR[n]=(p,rows)
def finish(emit=False):
 p0=here.parents[1]/'lean/RKCert/ReviewedNative'/(NAME+'.lean');ip=here/'receipts.json';txt='''module

public import Init

/-! Finite physical clock and ratio fibers on the original degree-180 ghost diagonal. -/
public section
namespace RKCert.Portable.SDIRK8GenuineMixedQuinticArithmeticGhost180
set_option maxRecDepth 5000
set_option maxHeartbeats 5000000
def B : Nat := 1 <<< 40
def pack (a : List Nat) : Nat := a.foldr (fun x v => x+B*v) 0
def gate (p : Nat) (f h u v q : List Nat) : Bool :=
  decide (1<p ∧ f.length≤69 ∧ h.length≤69 ∧ u.length≤69 ∧ v.length≤69 ∧ q.length≤138) &&
    [f,h,u,v].all (fun a => a.all (fun x => decide (x<p))) &&
    q.all (fun x => decide (p*x+1<B)) && decide (138*(p-1)^2<B) &&
    pack f*pack u+pack h*pack v == 1+p*pack q
''';info={}
 for n,(p,rows) in sorted(TR.items()):
  for l,r in zip('FHUVQ',rows):txt+='def '+n+l+' : List Nat := ['+', '.join(map(str,r))+']\n'
  txt+='theorem '+n+'Checked : gate '+str(p)+' '+' '.join(n+l for l in 'FHUVQ')+' = true := by decide\n';info[n]=sha256(repr(rows).encode()).hexdigest()
 txt+='end RKCert.Portable.'+NAME+'\nend\n';assert len(info)==60
 if emit:p0.write_text(txt);ip.write_text(json.dumps(info,sort_keys=True,separators=(',',':'))+'\n')
 else:assert p0.read_text()==txt and json.loads(ip.read_text())==info
 print('all 60 original-source finite clock and actual positive-degree ratio receipts',flush=True)
