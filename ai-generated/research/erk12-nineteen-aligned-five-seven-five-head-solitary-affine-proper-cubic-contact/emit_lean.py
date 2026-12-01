"""Emit kernel-checkable projection and finite quotient residue receipts."""
import json
from pathlib import Path
import subprocess
import sys

here=Path(__file__).resolve().parent
if len(sys.argv)==3:
    data=[json.loads(Path(s).read_text()) for s in sys.argv[1:]]
else:
    data=[json.loads(subprocess.check_output(
        [sys.executable,'-B',str(here/'replay.py'),mode,'--json'],text=True))
          for mode in ('mid','quartic')]

print('''module
public import Init

@[expose] public section

namespace ERK12.FiveHeadProperCubic

abbrev R := List Nat

def get (a : R) (i : Nat) : Nat := a[i]?.getD 0

-- 232 times 708² is the largest possible coefficient of either
-- product sum below, and is strictly smaller than base.
def base : Nat := 2^27
def pack (a : R) : Nat := a.foldr (fun x y => x+base*y) 0
def bounded (a : R) : Bool := a.all (fun x => x < 709)

def checkDigits (w : Nat) : R → Bool
  | [] => w == 0
  | a::as => (w%base)%709 == a && checkDigits (w/base) as

def quotientCheck (a b q r : R) (ia ib : Nat) : Bool :=
  a.length == 117 && b.length == 568 && q.length == 452 && r.length == 116 &&
  bounded a && bounded b && bounded q && bounded r &&
  (get a 116 * ia)%709 == 1 && (get b 567 * ib)%709 == 1 &&
  checkDigits (pack a * pack q + pack r) b

def bezoutCheck (a r u v : R) : Bool :=
  a.length == 117 && r.length == 116 && u.length == 116 && v.length == 116 &&
  bounded a && bounded r && bounded u && bounded v &&
  checkDigits (pack a * pack u + pack r * pack v) (1 :: List.replicate 231 0)

theorem noCarry : 232*708^2 + 708 < base := by decide

def rone (n : Nat) : R := 1 :: List.replicate (n-1) 0
def rzero (n : Nat) : R := List.replicate n 0

def radd (n : Nat) (a b : R) : R :=
  (List.range n).map (fun i => (get a i+get b i)%709)

def raw (a b : R) (n k : Nat) : Nat :=
  ((List.range n).foldl
    (fun v i => v + if i ≤ k then get a i * get b (k-i) else 0) 0) % 709

def step (m a : R) (i : Nat) : R :=
  let n := m.length
  (List.range (2*n-1)).map (fun j =>
    if i ≤ j ∧ j < i+n then
      (get a j + 709 - (get a (i+n) * get m (j-i))%709)%709
    else if j = i+n then 0 else get a j)

def rmul (m a b : R) : R :=
  let n := m.length
  (((List.range (n-1)).reverse).foldl (step m)
    ((List.range (2*n-1)).map (raw a b n))).take n

def pget (m : R) (a : List R) (i : Nat) : R := a[i]?.getD (rzero m.length)

def pcoef (m : R) (a b : List R) (k : Nat) : R :=
  (List.range a.length).foldl (fun z i =>
    if i ≤ k then radd m.length z (rmul m (pget m a i) (pget m b (k-i))) else z)
      (rzero m.length)

def localLead (m : R) (f g u w : List R) (n d : Nat) (fInv gInv : R) : Bool :=
  f.length == n+1 && g.length == d+1 && u.length == d && w.length == n &&
    rmul m (pget m f n) fInv == rone m.length &&
    rmul m (pget m g d) gInv == rone m.length

def wideBase : Nat := 2^32
def widePack (a : R) : Nat := a.foldr (fun x y => x+wideBase*y) 0
def grid (stride : Nat) (a : List R) : Nat :=
  a.foldr (fun row rest => widePack row+(wideBase^stride)*rest) 0
def gridBound (a : List R) (width : Nat) : Bool :=
  a.all (fun row => row.length ≤ width && bounded row)

-- The packed integer equality checks an entire bivariate Bézout
-- identity up to the monic t-modulus and exact multiples of 709.
def localGrid (m : R) (f g u v quot plus neg : List R) (n d : Nat) : Bool :=
  let td:=m.length
  let stride:=2*td-1
  let rawBound:=(n+d+2)*td*708^2
  td ≥ 2 && bounded m && f.length == n+1 && g.length == d+1 &&
  u.length == d && v.length == n &&
  [f,g,u,v].all (fun rows => gridBound rows td) &&
  quot.length == n+d && gridBound quot (td-1) &&
  plus.length == n+d && neg.length == n+d &&
  [plus,neg].all (fun rows => rows.all (fun rr => rr.length ≤ stride &&
       rr.all (fun x => 709*x < wideBase/2))) &&
  rawBound+1 < wideBase/2 &&
  grid stride f * grid stride u + grid stride g * grid stride v +
      709*grid stride neg ==
    1 + widePack (m++[1]) * grid stride quot + 709*grid stride plus

set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

theorem primeCheck : (List.range 25).all (fun n => 709%(n+2) != 0) = true :=
  by decide

theorem nodeCheck :
    (2*355-1 : Nat)%709 = 0 ∧
    (66*598^4 + 84*598^2 + 1 : Nat)%709 = (132*598^3+18*598 : Nat)%709 :=
  by decide''')

def list_def(name,a):
    print(f'\ndef {name} : R := [')
    for i in range(0,len(a),19):
        print('  '+', '.join(map(str,a[i:i+19]))+(',' if i+19<len(a) else ']'))

def grid_extras(m,f,g,u,v,n,d):
    m=m+[1]
    td=len(m)-1
    raw=[[0]*(2*td-1) for _ in range(n+d)]
    for a,b in ((f,u),(g,v)):
        for i,aa in enumerate(a):
          for j,bb in enumerate(b):
            for k,x in enumerate(aa):
              for l,y in enumerate(bb):
                raw[i+j][k+l]+=x*y
    quot=[];plus=[];neg=[]
    for i,a in enumerate(raw):
        if i==0:a[0]-=1
        z=[x%709 for x in a]
        w=[0]*(td-1)
        for j in range(td-2,-1,-1):
            w[j]=z[td+j]
            for k,x in enumerate(m):
                z[j+k]=(z[j+k]-w[j]*x)%709
        assert not any(z)
        q=a[:]
        for j,x in enumerate(w):
            for k,y in enumerate(m):
                q[j+k]-=x*y
        assert all(x%709==0 for x in q)
        quot.append(w)
        plus.append([max(x//709,0) for x in q])
        neg.append([max(-x//709,0) for x in q])
    return quot,plus,neg

for xi, (f,g,q,r,u,v,fi,gi), bank in data:
    p=f'r{xi}'
    for nm,a in zip(('F','G','Q','Rem','U','V'),(f,g,q,r,u,v)):
        list_def(p+nm,a)
    print(f'\ntheorem {p}Quotient : quotientCheck {p}F {p}G {p}Q {p}Rem {fi} {gi} = true := by decide')
    print(f'\ntheorem {p}Bezout : bezoutCheck {p}F {p}Rem {p}U {p}V = true := by decide')
    for i,(m,n,d,f,g,u,v,fi,gi) in enumerate(bank):
        j=p+f'T{i}'
        for name,a,ty in zip(('Mod','F','G','U','V','FInv','GInv'),
                              (m,f,g,u,v,fi,gi),
                              ('R','List R','List R','List R','List R','R','R')):
            print(f'\ndef {j}{name} : {ty} := {a}')
        names=' '.join(j+s for s in ('Mod','F','G','U','V'))
        print(f'\ntheorem {j}Leading : localLead {names} {n} {d} {j}FInv {j}GInv = true := by decide')
        for name,arr in zip(('Q','Plus','Neg'),grid_extras(m,f,g,u,v,n,d)):
            print(f'\ndef {j}{name} : List R := {arr}')
        print(f'\ntheorem {j}Bezout : localGrid {names} {j}Q {j}Plus {j}Neg {n} {d} = true := by decide')

print('\nend ERK12.FiveHeadProperCubic')
