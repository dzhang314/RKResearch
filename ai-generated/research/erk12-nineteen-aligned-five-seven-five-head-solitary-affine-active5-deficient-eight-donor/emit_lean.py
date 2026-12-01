"""Emit the portable two-residue Bézout certificate from the exact replay."""
import json
from pathlib import Path
import subprocess
import sys

dir_path=Path(__file__).resolve().parent
data={k:json.loads(subprocess.check_output([sys.executable,str(dir_path/'replay.py'),k,'--json'],text=True))
      for k in ('mid','quartic')}

print('''module
public import Init

@[expose] public section

namespace ERK12.FiveHeadDeficientActive5Eight

def dot (sum : Nat) : List Nat → List Nat → Nat
  | a :: as, b :: bs => dot (sum + a*b) as bs
  | _, _ => sum

def coeff (a bRev : List Nat) (lb i : Nat) : Nat :=
  if i < lb then dot 0 a (bRev.drop (lb - 1 - i))
  else dot 0 a (List.replicate (i + 1 - lb) 0 ++ bRev)

def leading (f g : List Nat) (i j : Nat) : Bool :=
  f.length == 197 && g.length == 113 &&
    ((f.getLast?.getD 0)*i)%479 == 1 && ((g.getLast?.getD 0)*j)%479 == 1

def block (f g uRev vRev : List Nat) (start n : Nat) : Bool :=
  uRev.length == 112 && vRev.length == 196 &&
    (List.range n).all (fun k =>
      let i := start + k
      (coeff f uRev 112 i + coeff g vRev 196 i)%479 ==
        (if i == 0 then 1 else 0))

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

theorem primeCheck : (List.range 21).all (fun n => 479%(n+2) != 0) = true :=
  by decide

theorem residueCheck :
    (2*240-1 : Nat)%479 = 0 ∧
    ((66*163^4 + 84*163^2 + 1 : Nat)%479 = (132*163^3 + 18*163 : Nat)%479) :=
  by decide''')

def defn(k,a,v):
    print(f'\ndef {k}{a} : List Nat := [')
    for i in range(0,len(v),20):
        print('  '+', '.join(map(str,v[i:i+20]))+(',' if i+20<len(v) else ']'))

for k,(f,g,u,v,i,j) in data.items():
    defn(k,'F',f);defn(k,'G',g);defn(k,'URev',u[::-1]);defn(k,'VRev',v[::-1])
    print(f'\ntheorem {k}Leading : leading {k}F {k}G {i} {j} = true := by decide\n')
    for m,h in enumerate(range(0,308,28)):
        print(f'theorem {k}Block{m} : block {k}F {k}G {k}URev {k}VRev {h} {min(28,308-h)} = true := by decide')
print('''
-- The certified lengths make every coefficient above 307 zero.
end ERK12.FiveHeadDeficientActive5Eight''')
