from pathlib import Path
import contextlib,io,sys
from flint import nmod_mat
import direct
n='SDIRK9FiveLiveSignedPair';home=Path(__file__).resolve().parent;dest=home.parents[1]/'lean/RKCert/ReviewedNative'/(n+'.lean')
def build():
 s='''module

public import Init

/-! Complete Sylvester inverse and occupied nominal level receipts for five-node support. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9FiveLiveSignedPair
def dp (a b : List Nat) : Nat := (List.zipWith (·*·) a b).sum
def trM (a : List (List Nat)) : List (List Nat) :=
  (List.range 10).map (fun j => a.map (fun row => row[j]!))
def mm (a b : List (List Nat)) (p : Nat) : List (List Nat) :=
  a.map (fun row => (trM b).map (fun col => dp row col % p))
def ident : List (List Nat) := (List.range 10).map (fun i => (List.range 10).map (fun j => if i=j then 1 else 0))
'''
 for p,q in [(349,157),(383,311)]:
  with contextlib.redirect_stdout(io.StringIO()):_,S,levels=direct.rows(p,q)
  I=[[int(x)for x in row]for row in nmod_mat(S,p).inv().tolist()]
  s+=f'theorem sylvester{p} : mm {S} {I} {p} = ident := by decide\n'
  s+=f'theorem levels{p} : ({levels[:7]} : List Nat).all (· != 0) = true ∧ ({levels[-1]} : Nat) = 0 := by decide\n'
 s+='end RKCert.Portable.'+n+'\nend\n'
 if '--emit' in sys.argv:dest.write_text(s)
 else:assert dest.read_text()==s
 print('two complete Sylvester inverses and two sets of actual nominal-level readings')
if __name__=='__main__':build()
