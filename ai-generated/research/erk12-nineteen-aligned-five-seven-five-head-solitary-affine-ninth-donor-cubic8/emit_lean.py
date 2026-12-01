"""Emit portable modular guard and norm-inverse receipts from replay.py."""
import json
from pathlib import Path
import subprocess
import sys

data=json.loads(subprocess.check_output(
  [sys.executable,'-B',str(Path(__file__).with_name('replay.py')),'--json'],text=True))

print('''module
public import Init

@[expose] public section

namespace ERK12.FiveHeadNinthDonorCubic8

structure P4 where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq

def pOne : P4 := ⟨1,0,0,0⟩

def pMul (h u v : P4) : P4 :=
  let r6 := (u.d*v.d)%479
  let r5 := (u.c*v.d+u.d*v.c-h.d*r6)%479
  let r4 := (u.b*v.d+u.c*v.c+u.d*v.b-h.c*r6-h.d*r5)%479
  ⟨(u.a*v.a-h.a*r4)%479,
   (u.a*v.b+u.b*v.a-h.a*r5-h.b*r4)%479,
   (u.a*v.c+u.b*v.b+u.c*v.a-h.a*r6-h.b*r5-h.c*r4)%479,
   (u.a*v.d+u.b*v.c+u.c*v.b+u.d*v.a-h.b*r6-h.c*r5-h.d*r4)%479⟩

def guardCheck (h : P4) (xs : List (P4 × P4)) : Bool :=
  xs.length == 6 && xs.all (fun (a,b) => decide (pMul h a b = pOne))

theorem primeCheck : (List.range 21).all (fun n => 479%(n+2) != 0) = true :=
  by decide

theorem nodeCheck :
    (2*240-1 : Nat)%479 = 0 ∧
    ([64,163,317,416] : List Nat).all
      (fun x => (66*x^4+84*x^2+1)%479 == (132*x^3+18*x)%479) = true :=
  by decide
''')
def p4(ls):
    return '⟨'+','.join(map(str,ls))+'⟩'
for root,h,pairs in data:
    assert h[-1]==1
    print(f'theorem residue{root} : guardCheck {p4(h[:-1])}')
    print('    [' + ', '.join(f'({p4(a)},{p4(b)})' for a,b in pairs) + '] = true := by decide\n')
print('end ERK12.FiveHeadNinthDonorCubic8')
