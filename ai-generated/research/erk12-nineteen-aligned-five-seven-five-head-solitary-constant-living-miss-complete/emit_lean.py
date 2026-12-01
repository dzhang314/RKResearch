"""Emit carry-checked stock arithmetic for the 60 designations."""
import json
from pathlib import Path
import subprocess
import sys

root=Path(__file__).resolve().parent
data=json.loads(subprocess.check_output(
    [sys.executable,'-B',str(root/'replay.py'),'--json'],text=True))

print('''module
public import Init

@[expose] public section

namespace ERK12.ConstantLivingMiss

def base : Nat := 1 <<< 28
def pack (a : List Nat) : Nat := a.foldr (fun x y => x+base*y) 0

def gate (n m : Nat) (f g u v q : List Nat) (fi gi : Nat) : Bool :=
  f.length == n+1 && g.length == m+1 && u.length == m && v.length == n &&
  q.length == n+m &&
  [f,g,u,v].all (fun a => a.all (fun k => k<479)) &&
  q.all (fun k => 1+479*k<base) &&
  decide ((n+m+2)*478^2<base) &&
  (f[n]?.getD 0*fi)%479 == 1 && (g[m]?.getD 0*gi)%479 == 1 &&
  pack f * pack u + pack g * pack v == 1+479*pack q

set_option maxRecDepth 9000
set_option maxHeartbeats 2000000

theorem primeCheck : (List.range 20).all (fun n => 479%(n+2) != 0) = true :=
  by decide

theorem fixedRoots :
    ([64,163,240,317,416] : List Nat).all (fun x =>
      (132*x^5+300*x^3+20*x)%479 == (330*x^4+120*x*x+1)%479) = true :=
  by decide''')
for xi,rho,tests in data:
    for i,(n,m,f,g,u,v,q,fi,gi) in enumerate(tests):
        a=f'j{xi}_{rho}_{i}'
        for label,vec in zip(('F','G','U','V','Q'),(f,g,u,v,q)):
            print(f'\ndef {a}{label} : List Nat := {vec}')
        names=' '.join(a+v for v in ('F','G','U','V','Q'))
        print(f'\ntheorem {a} : gate {n} {m} {names} {fi} {gi} = true := by decide')

print('\nend ERK12.ConstantLivingMiss')
