"""Emit portable unit and Bézout checks in the two fixed quartic residue rings."""
import json
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
data = json.loads(subprocess.check_output(
    [sys.executable, '-B', str(here/'replay.py'), '--json'], text=True))

print('''module
public import Init

@[expose] public section

namespace ERK12.FiveHeadProperQuadratic

abbrev R := List Nat

def get (a : R) (i : Nat) : Nat := a[i]?.getD 0
def one : R := [1,0,0,0]
def zero : R := [0,0,0,0]

def add (a b : R) : R :=
  (List.range 4).map (fun i => (get a i+get b i)%43)

def raw (a b : R) (k : Nat) : Nat :=
  ((List.range 4).foldl
    (fun n i => n + if i ≤ k then get a i * get b (k-i) else 0) 0) % 43

def step (m a : R) (i : Nat) : R :=
  (List.range 7).map (fun j =>
    if i ≤ j ∧ j < i+4 then
      (get a j + 43 - (get a (i+4) * get m (j-i))%43)%43
    else if j = i+4 then 0 else get a j)

def mul (m a b : R) : R :=
  (([2,1,0] : List Nat).foldl (step m)
    ((List.range 7).map (raw a b))).take 4

def pget (a : List R) (i : Nat) : R := a[i]?.getD zero

def coeff (m : R) (a b : List R) (k : Nat) : R :=
  (List.range a.length).foldl (fun s i =>
    if i ≤ k then add s (mul m (pget a i) (pget b (k-i))) else s) zero

def checks (m : R) (f g u v : List R) (fInv gInv : R) : Bool :=
  f.length == 6 && g.length == 11 && u.length == 10 && v.length == 5 &&
  mul m (pget f 5) fInv == one && mul m (pget g 10) gInv == one &&
  (List.range 15).all (fun k => add (coeff m f u k) (coeff m g v k) ==
    if k == 0 then one else zero)

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem primeCheck : (List.range 5).all (fun n => 43%(n+2) != 0) = true :=
  by decide

theorem places :
    (2*22-1 : Nat)%43 = 0 ∧
    (66*42^4+84*42^2+1 : Nat)%43 = (132*42^3+18*42 : Nat)%43 :=
  by decide''')

for xi, mod, (sing,inv), (f,g,u,v), (fInv,gInv) in data:
    prefix = f'r{xi}'
    for name, a, ty in zip(('Mod','Sing','SingInv','F','G','U','V','FInv','GInv'),
                         (mod,sing,inv,f,g,u,v,fInv,gInv),
                         ('R','R','R','List R','List R','List R','List R','R','R')):
        print(f'\ndef {prefix}{name} : {ty} := {a}')
    names = ' '.join(prefix+s for s in ('Mod','F','G','U','V','FInv','GInv'))
    print(f'\ntheorem {prefix}Bezout : checks {names} = true := by decide')
    print(f'theorem {prefix}SingularUnit : '
          f'mul {prefix}Mod {prefix}Sing {prefix}SingInv = one := by decide')

print('\nend ERK12.FiveHeadProperQuadratic')
