import contextlib,io,sys
from pathlib import Path
import fibres
from flint import nmod_mat
n='SDIRK9ThirdSingletonClockCollisions';home=Path(__file__).resolve().parent;dest=home.parents[1]/'lean/RKCert/ReviewedNative'/(n+'.lean')
def build():
 s='''module

public import Init

/-! Finite homogeneous rank and split-direction receipts for the ordinary two-site gate. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ThirdSingletonClockCollisions
def dp (a b : List Nat) : Nat := (List.zipWith (·*·) a b).sum
def trM (a : List (List Nat)) : List (List Nat) :=
  (List.range 6).map (fun j => a.map (fun row => row[j]!))
def matProd (a b : List (List Nat)) (p : Nat) : List (List Nat) :=
  a.map (fun row => (trM b).map (fun col => dp row col % p))
def ident : List (List Nat) := (List.range 6).map (fun i => (List.range 6).map (fun j => if i=j then 1 else 0))
def hor (cs : List Nat) (x p : Nat) : Nat := cs.foldr (fun c q => (c+q*x)%p) 0
'''
 for tag,p,q in fibres.PLACES:
  with contextlib.redirect_stdout(io.StringIO()):heads,mu=fibres.head(tag,p,q)
  for ag in heads:
   w=ag[0]
   with contextlib.redirect_stdout(io.StringIO()):out=fibres.scan(tag,p,q,ag,mu)
   f=out[0][2];a,b=out[0][3]
   s+=f'theorem directions{p}_{w} : hor {f} {a} {p} = 0 ∧ hor {f} {b} {p} = 0 ∧ ({f[2]} : Nat) ≠ 0 ∧ ({a} : Nat) ≠ {b} := by decide\n'
   for _,line,_,_,_,P,ix,d in out:
    mat=nmod_mat([P[i]for i in ix],p);M=[[int(v)for v in r]for r in mat.tolist()];S=[[int(v)for v in r]for r in mat.inv().tolist()]
    s+=f'theorem veto{p}_{w}_{line} : matProd {M} {S} {p} = ident := by decide\n'
 s+='end RKCert.Portable.'+n+'\nend\n'
 if '--emit' in sys.argv:dest.write_text(s)
 else:assert dest.read_text()==s
 print('six complete split homogeneous direction quadratics and twelve inverse six-by-six minors')
if __name__=='__main__':build()
