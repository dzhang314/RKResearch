"""Emit exact unit leaders and Bézout checks for the vanishing calibration mod 59."""
import json
from pathlib import Path
import subprocess
import sys

parent=Path(__file__).resolve().parent
data=[json.loads(subprocess.check_output(
    [sys.executable,'-B',str(parent/'replay.py'),mode,'--json'],text=True))
      for mode in ('mid','quartic')]

print('''module
public import Init

@[expose] public section

namespace ERK12.FiveHeadProperZeroCalibration

def dot (sum : Nat) : List Nat → List Nat → Nat
  | a :: as, b :: bs => dot (sum+a*b) as bs
  | _, _ => sum

def coeff (a bRev : List Nat) (lb i : Nat) : Nat :=
  if i < lb then dot 0 a (bRev.drop (lb-1-i))
  else dot 0 a (List.replicate (i+1-lb) 0 ++ bRev)

def leading (f g : List Nat) (n m a b : Nat) : Bool :=
  f.length == n+1 && g.length == m+1 &&
    ((f.getLast?.getD 0)*a)%59 == 1 && ((g.getLast?.getD 0)*b)%59 == 1

def block (f g uRev vRev : List Nat) (n m start len : Nat) : Bool :=
  uRev.length == m && vRev.length == n &&
    (List.range len).all (fun i =>
      let j := start+i
      (coeff f uRev m j + coeff g vRev n j)%59 == if j == 0 then 1 else 0)

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

theorem primeCheck : (List.range 6).all (fun n => 43%(n+2) != 0) = true :=
  by decide

theorem nodeCheck :
    (2*30-1 : Nat)%59 = 0 ∧
    (66*29^4 + 84*29^2 + 1 : Nat)%59 = (132*29^3+18*29 : Nat)%59 :=
  by decide''')

def data_def(name,values):
    print(f'\ndef {name} : List Nat := [')
    for i in range(0,len(values),20):
        print('  '+', '.join(map(str,values[i:i+20]))+(',' if i+20<len(values) else ']'))

for root,pairs in data:
    for typ,(f,g,u,v,a,b) in zip(('Gate',),pairs):
        t=f'r{root}{typ}'
        n,m=len(f)-1,len(g)-1
        for name,vals in zip(('F','G','URev','VRev'),(f,g,u[::-1],v[::-1])):
            data_def(t+name,vals)
        print(f'\ntheorem {t}Leading : leading {t}F {t}G {n} {m} {a} {b} = true := by decide')
        for i,lo in enumerate(range(0,n+m,26)):
            print(f'theorem {t}Block{i} : block {t}F {t}G {t}URev {t}VRev {n} {m} {lo} {min(26,n+m-lo)} = true := by decide')

print('''
-- Each product has degree below the sum of the two checked degrees.
end ERK12.FiveHeadProperZeroCalibration''')
