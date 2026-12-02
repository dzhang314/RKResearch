from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from math import prod
import sys
import direct
n='SDIRK9OrdinaryFirstSlackSquare';home=Path(__file__).resolve().parent
def inverse(a,p):
 N=len(a);m=[r[:]+[int(i==j)for j in range(N)]for i,r in enumerate(a)]
 for j in range(N):
  k=next(i for i in range(j,N)if m[i][j]%p);m[j],m[k]=m[k],m[j];iv=pow(m[j][j],-1,p);m[j]=[x*iv%p for x in m[j]]
  for i in range(N):
   if i!=j:
    v=m[i][j];m[i]=[(x-v*y)%p for x,y in zip(m[i],m[j])]
 return [r[N:]for r in m]
def build():
 s='''module

public import Init

/-! Finite full marked fibres of the genuine ordinary first-slack square. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9OrdinaryFirstSlackSquare
set_option maxRecDepth 3000
def atN (v : List Nat) (i : Nat) : Nat := v[i]?.getD 0
def atM (a : List (List Nat)) (i j : Nat) : Nat := atN (a[i]?.getD []) j
def rowDot (a b : List Nat) : Nat :=
  (List.range a.length).foldl (fun s i => s+atN a i * atN b i) 0
def sys (p : Nat) (h d : List Nat) : List (List Nat) :=
  ((List.range 5).map fun (m : Nat) => (h.map fun x => x^m % p) ++ [0]) ++
  ((List.range 3).map fun (m : Nat) =>
    ((List.range 5).map fun (i : Nat) => (atN h i)^m*atN d i % p) ++ [0,(atN h 5)^m % p])
def check (p : Nat) (h d rhs w : List Nat) (inv : List (List Nat)) (res : Nat) : Bool :=
  let a := sys p h d
  ((List.range 7).all fun i => (List.range 7).all fun j =>
    ((List.range 7).foldl (fun s k => s+atM inv i k * atM a k j) 0 % p) ==
      (if i == j then 1 else 0)) &&
  ((List.range 8).all fun i => rowDot (a[i]?.getD []) w % p == atN rhs i) &&
  ((atN w 6)^2 + atN w 5*((List.range 5).foldl (fun s i => s+atN w i*(atN d i)^2) 0)) % p == res &&
  decide (0 < res ∧ res < p)
def D (q : Int) : Int := ([9088,33280,-890624,87808,10756480,-23126432,18823840,-6588344,823543] : List Int).foldr (fun c z => c+q*z) 0
def lead (q : Int) : Int := q^3-4*q^2-q+2
def F (q z : Int) : Int := lead q*z^2 + (2*q^4-14*q^3+22*q^2+10*q-12)*z -8*q^4+40*q^3-48*q^2-8*q+16
def roots (p q z u : Int) : Bool :=
  D q % p == 0 && decide (lead q % p ≠ 0) && decide (z % p ≠ u % p) &&
  decide (z % p ≠ 2*q % p) && decide (u % p ≠ 2*q % p) && F q z % p == 0 && F q u % p == 0
'''
 for p,q in [(1009,277),(1021,499)]:
  with redirect_stdout(StringIO()):data=direct.source(p,q)
  s+=f'theorem roots{p} : roots {p} {q} {data[0][2]} {data[1][2]} = true := by decide\n'
  for p,q,z,h,d,hs,a,rhs,dt,w,r in data:
   inv=inverse(a[:7],p);args=[hs,d,rhs,w,inv]
   s+=f'theorem fibre{p}x{z} : check {p} '+' '.join(str(x)for x in args)+f' {r} = true := by decide\n'
 s+='end RKCert.Portable.'+n+'\nend\n';p=home.parents[1]/'lean/RKCert/ReviewedNative'/(n+'.lean')
 if '--emit' in sys.argv:p.write_text(s)
 else:assert s==p.read_text()
 print('six complete modular root and invertible matrix/square public receipts verified')
if __name__=='__main__':build()
