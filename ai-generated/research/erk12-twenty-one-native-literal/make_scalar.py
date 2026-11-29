"""Compact per-power modular certificates for the actual four paired scalar masses."""
import gzip,json,sys
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
from math import lcm
from flint import fmpq_poly as P, fmpq as Q
src=Path(sys.argv[1])
with gzip.open(src,'rb')as f:d=f.read()
assert sha256(d).hexdigest()=='69b89f8861c4f57bbd8ebeb6d7d8746247e6d981006801f894a7cb8564759a18'
D=json.loads(d)
poly=lambda seq:P([Q(t)for t in seq])
p=poly(D['vpoly'])
a=poly(D['s2']);v2=P([0,0,1]);t=poly(D['t']);q=(t*t)%p
def form(h):
    h=h.coeffs()
    d=lcm(*(int(t.denominator)for t in h))
    ll=', '.join(('('+str(t*d)+')')if t<0 else str(t*d)for t in h)
    return '⟨['+ll+'], '+str(d)+'⟩'
A=['import ScalarCore','import Weights','namespace ERK12Native.Physical',
   'open ERK12Native.Root','set_option maxRecDepth 15000','set_option maxHeartbeats 0']
recipes=(('sPower',a),('vPower',v2),('tPower',q))
for name,r in recipes:
    A+=[f'def {name} : Nat → RatPoly']
    for j in range(7):
        z=form((r**j)%p)
        if name=='sPower' and j==1:z='⟨s2Num,s2Den⟩'
        A+=[f'  | {j} => {z}']
    A+=['  | _ => ⟨[1],1⟩']
A+=['def tOriginal : RatPoly := ⟨tNum,tDen⟩',
    'theorem tFirst : (tOriginal.mul tOriginal).eqAt rootPoly (tPower 1)=true := by decide +kernel',
    'theorem upperT : (clk 10).eqCheck ⟨(ERK12Native.add [tDen] tNum,[]),2*tDen⟩=true := by decide +kernel',
    'def baseMass : Nat→RatPoly',
    '  | 0 => ⟨pairMass0.num.1,pairMass0.den⟩',
    '  | 1 => ⟨pairMass1.num.1,pairMass1.den⟩',
    '  | 2 => ⟨pairMass2.num.1,pairMass2.den⟩',
    '  | _ => ⟨pairMass3.num.1,pairMass3.den⟩',
    'theorem massSecondZero : pairMass0.num.2=[] ∧ pairMass1.num.2=[] ∧ pairMass2.num.2=[] ∧ pairMass3.num.2=[] := by decide +kernel']
for name,r in recipes:
    A+=[f'theorem {name}One : {name} 0=⟨[1],1⟩ := rfl']
    for j in range(6):A+=[f'theorem {name}Step{j} : (({name} {j}).mul ({name} 1)).eqAt rootPoly ({name} {j+1})=true := by decide +kernel']
    A+=[f'theorem {name}Positive : (List.range 7).all (fun j=>decide (0 < ({name} j).den))=true := by decide +kernel',
        f'theorem {name}Step (j : Nat) (h : j<6) : (({name} j).mul ({name} 1)).eqAt rootPoly ({name} (j+1))=true := by',
        '  have hj : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega',
        '  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl']
    A+=[f'  · exact {name}Step{j}'for j in range(6)]
A+=['theorem baseMassPositive : (List.range 4).all (fun j=>decide (0 < (baseMass j).den))=true := by decide +kernel',
    'def evenRaw (j : Nat) : RatPoly :=',
    '  ((((baseMass 0).add ((baseMass 1).mul (sPower j))).add ((baseMass 2).mul (vPower j))).add',
    '    ((baseMass 3).mul (tPower j))).scale 2',
    'def evenExpected (j : Nat) : RatPoly :=',
    '  if j<6 then ⟨[1],Int.ofNat (2*j+1)⟩',
    '  else ⟨ERK12Native.add [bushDen] (smul 4096 bushNum),13*bushDen⟩']
A+=['theorem evenExpectedPositive : (List.range 7).all (fun j=>decide (0 < (evenExpected j).den))=true := by decide +kernel']
for j in range(7):A+=[f'theorem evenMoment{j} : (evenRaw {j}).eqAt rootPoly (evenExpected {j})=true := by decide +kernel']
A+=['theorem evenCert (j : Nat) (h : j<7) : (evenRaw j).eqAt rootPoly (evenExpected j)=true := by',
    '  have hj : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega',
    '  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl']
A+=[f'  · exact evenMoment{j}'for j in range(7)]
A+=['end ERK12Native.Physical','#print axioms ERK12Native.Physical.evenMoment6']
Path(sys.argv[2]).write_text('\n'.join(A)+'\n')
