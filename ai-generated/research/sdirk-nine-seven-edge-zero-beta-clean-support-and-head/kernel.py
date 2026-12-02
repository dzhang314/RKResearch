import io,contextlib,sys
from pathlib import Path
import direct
n='SDIRK9ZeroBetaCleanHead';home=Path(__file__).resolve().parent;dst=home.parents[1]/'lean/RKCert/ReviewedNative'/(n+'.lean')
def build():
 s='''module

public import Init

/-! Small arithmetic controls for a genuine sole-remaining-stage support cut. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ZeroBetaCleanHead

def rowCount (k j : Nat) : Nat :=
  if j=0 ∨ j=7 ∨ j=k then 1 else 2
def offCount (l k j : Nat) : Nat := if l≤j ∧ j<k then 1 else 0
def visible (l k j : Nat) : Nat :=
  ((List.range 8).map (fun f => if f<j then 0 else
    (if 6-j≤7-f then rowCount k f-offCount l k f else 0) +
    (if 6-j≤6-f then offCount l k f else 0))).sum
def audit (l k j : Nat) : Bool :=
  if 0<l ∧ l≤j ∧ j<k ∧ k≤6 then visible l k j == 3 else true
theorem allBlocks : (List.range 7).all (fun l => (List.range 7).all (fun k => (List.range 7).all (fun j => audit l k j))) = true := by decide
'''
 for p,q,z in[(383,311,7),(1151,37,11)]:
  with contextlib.redirect_stdout(io.StringIO()):_,b,weights,tap,S=direct.physical(p,q,z)
  t=2*q%p;c=3*q%p;Y=(t*t-2*t-1)*pow(2,-1,p)%p;lam=weights[-1]*Y*S%p
  s+=f'theorem third{p} : ({weights[-1]}*{S}*{Y})%{p} = ({lam} : Nat) ∧ ({lam} : Nat) ≠ 0 ∧ ({tap} : Nat) ≠ 0 ∧ ({b} : Nat) ≠ {z} := by decide\n'
 s+='end RKCert.Portable.'+n+'\nend\n'
 if '--emit' in sys.argv:dst.write_text(s)
 else:assert s==dst.read_text()
 print('all 35 literal isolation profiles and two actual good-place nonzero-tap controls')
if __name__=='__main__':build()
