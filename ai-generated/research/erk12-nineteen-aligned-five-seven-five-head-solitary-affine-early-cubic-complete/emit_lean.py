"""Emit the 40 small exact leading-coefficient and Bézout checks."""
from pathlib import Path
import json
import subprocess
import sys

rows=json.loads(subprocess.check_output(
    [sys.executable,'-B',str(Path(__file__).with_name('replay.py')),'--json'],text=True))
print('''module
public import Init

@[expose] public section

namespace ERK12.AffineEarlyCubicComplete

def dot (sum : Nat) : List Nat → List Nat → Nat
  | a :: as, b :: bs => dot (sum+a*b) as bs
  | _, _ => sum

def coeff (a bRev : List Nat) (lb j : Nat) : Nat :=
  if j < lb then dot 0 a (bRev.drop (lb-1-j))
  else dot 0 a (List.replicate (j+1-lb) 0 ++ bRev)

def check (f g uRev vRev : List Nat) (n m a b : Nat) : Bool :=
  f.length == n+1 && g.length == m+1 &&
    uRev.length == m && vRev.length == n &&
    ((f.getLast?.getD 0)*a)%479 == 1 && ((g.getLast?.getD 0)*b)%479 == 1 &&
    (List.range (n+m)).all (fun j =>
      (coeff f uRev m j + coeff g vRev n j)%479 == if j == 0 then 1 else 0)

set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

theorem primeCheck : (List.range 21).all (fun n => 479%(n+2) != 0) = true :=
  by decide

theorem nodeCheck :
    ([64,163,240,317,416] : List Int).all
      (fun x => (132*x^5-330*x^4+300*x^3-120*x^2+20*x-1)%479 == 0) =
      true := by decide
''')
def ls(x):
    return '['+','.join(map(str,x))+']'
for a,b,qq in rows:
    for typ,(f,g,u,v,j,k) in zip(('Early','Tenth'),qq):
        print(f'theorem xi{a}theta{b}{typ} : check')
        print(f'    {ls(f)} {ls(g)}')
        print(f'    {ls(u[::-1])} {ls(v[::-1])}')
        print(f'    {len(f)-1} {len(g)-1} {j} {k} = true := by decide\n')
print('end ERK12.AffineEarlyCubicComplete')
