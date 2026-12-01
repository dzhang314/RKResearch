"""Emit exact residue leading-coefficient and Bézout checks from replay.py."""
import json
from pathlib import Path
import subprocess
import sys

parent=Path(__file__).resolve().parent
data=sum((json.loads(subprocess.check_output(
    [sys.executable,'-B',str(parent/'replay.py'),mode,'--json'],text=True))
          for mode in ('mid','quartic')), [] )

print('''module
public import Init

@[expose] public section

namespace ERK12.FiveHeadFullActive5Eight

def dot (sum : Nat) : List Nat → List Nat → Nat
  | a :: as, b :: bs => dot (sum+a*b) as bs
  | _, _ => sum

def coeff (a bRev : List Nat) (lb i : Nat) : Nat :=
  if i < lb then dot 0 a (bRev.drop (lb-1-i))
  else dot 0 a (List.replicate (i+1-lb) 0 ++ bRev)

def check (f g uRev vRev : List Nat) (a b : Nat) : Bool :=
  f.length == 15 && g.length == 50 && uRev.length == 49 && vRev.length == 14 &&
    ((f.getLast?.getD 0)*a)%479 == 1 && ((g.getLast?.getD 0)*b)%479 == 1 &&
    (List.range 63).all (fun i =>
      (coeff f uRev 49 i + coeff g vRev 14 i)%479 == if i == 0 then 1 else 0)

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

theorem primeCheck : (List.range 21).all (fun n => 479%(n+2) != 0) = true :=
  by decide

theorem residueCheck :
    (2*240-1 : Nat)%479 = 0 ∧
    ([64,163,317,416] : List Nat).all
      (fun x => (66*x^4+84*x^2+1)%479 == (132*x^3+18*x)%479) = true :=
  by decide''')

def data_def(name,values):
    print(f'\ndef {name} : List Nat := [')
    for i in range(0,len(values),20):
        print('  '+', '.join(map(str,values[i:i+20]))+(',' if i+20<len(values) else ']'))

for n,(f,g,u,v,a,b) in data:
    for name,vals in zip(('F','G','URev','VRev'),(f,g,u[::-1],v[::-1])):
        data_def(f'r{n}{name}',vals)
    print(f'\ntheorem residue{n} : check r{n}F r{n}G r{n}URev r{n}VRev {a} {b} = true := by decide')

print('''
-- The asserted lengths bound each product's degree by 62.
end ERK12.FiveHeadFullActive5Eight''')
