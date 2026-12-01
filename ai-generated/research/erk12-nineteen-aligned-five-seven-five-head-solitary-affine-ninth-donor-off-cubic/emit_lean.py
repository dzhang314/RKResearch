"""Emit the five exact leading-coefficient and both Bézout-pair checks."""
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

namespace ERK12.FiveHeadNinthDonorOffCubic

def dot (sum : Nat) : List Nat → List Nat → Nat
  | a :: as, b :: bs => dot (sum+a*b) as bs
  | _, _ => sum

def coeff (a bRev : List Nat) (lb i : Nat) : Nat :=
  if i < lb then dot 0 a (bRev.drop (lb-1-i))
  else dot 0 a (List.replicate (i+1-lb) 0 ++ bRev)

def leading (f g : List Nat) (n m a b : Nat) : Bool :=
  f.length == n+1 && g.length == m+1 &&
    ((f.getLast?.getD 0)*a)%479 == 1 && ((g.getLast?.getD 0)*b)%479 == 1

def block (f g uRev vRev : List Nat) (n m start len : Nat) : Bool :=
  uRev.length == m && vRev.length == n &&
    (List.range len).all (fun i =>
      let j := start+i
      (coeff f uRev m j + coeff g vRev n j)%479 == if j == 0 then 1 else 0)

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

theorem primeCheck : (List.range 21).all (fun n => 479%(n+2) != 0) = true :=
  by decide

theorem nodeCheck :
    (2*240-1 : Nat)%479 = 0 ∧
    ([64,163,317,416] : List Nat).all
      (fun x => (66*x^4+84*x^2+1)%479 == (132*x^3+18*x)%479) = true :=
  by decide

-- Modulo 3X²−15X+20, the exact ratio (X−4)/(X−2)² is 3(X−2).
def conv (a b : List Int) (i : Nat) : Int :=
  (List.range (i+1)).foldl (fun s j => s+(a[j]?.getD 0)*(b[i-j]?.getD 0)) 0

theorem shapeRatio :
    (List.range 4).all (fun i =>
      (([-4,1] : List Int)[i]?.getD 0) - 3*conv [4,-4,1] [-2,1] i ==
         conv [20,-15,3] [1,-1] i) = true := by decide'''.replace('\n \n','\n\n'))

def data_def(name,values):
    print(f'\ndef {name} : List Nat := [')
    for i in range(0,len(values),20):
        print('  '+', '.join(map(str,values[i:i+20]))+(',' if i+20<len(values) else ']'))

for root,pairs in data:
    for typ,(f,g,u,v,a,b) in zip(('High','Low'),pairs):
        t=f'r{root}{typ}'
        n,m=len(f)-1,len(g)-1
        for name,vals in zip(('F','G','URev','VRev'),(f,g,u[::-1],v[::-1])):
            data_def(t+name,vals)
        print(f'\ntheorem {t}Leading : leading {t}F {t}G {n} {m} {a} {b} = true := by decide')
        for i,lo in enumerate(range(0,n+m,26)):
            print(f'theorem {t}Block{i} : block {t}F {t}G {t}URev {t}VRev {n} {m} {lo} {min(26,n+m-lo)} = true := by decide')

print('''
-- Each product has degree below the sum of the two checked degrees.
end ERK12.FiveHeadNinthDonorOffCubic''')
