#!/usr/bin/env python3
"""Write compact portable Lean checks of the actual hidden-square polynomials."""
from pathlib import Path
r=iter(Path('repeat_meshes.txt').read_text().splitlines())
n,_=map(int,next(r).split())
rows=[]
for _ in range(n):
 k,_,_,_,_,_=map(int,next(r).split())
 cols=tuple(tuple(map(int,next(r).split()))for _ in range(4))
 rows.append((k,tuple(zip(*cols))))
head="""import Init

/-! Coefficient receipts for the visible-ordinary pair plus one true zero,
and for two distinct physical copies of the high zero. -/
namespace RKCert.ERK10MixedHiddenSquare
open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 20000

structure Table where
  id : Nat
  rows : List (Int × Int × Int × Int)

def meshes : List Table := [
"""
body=',\n'.join(' ⟨'+str(k)+',['+','.join('('+','.join(map(str,z))+')' for z in a)+']⟩' for k,a in rows)
tail="""]

def inv (x : Int) : Int :=
  (#[0,1,7,9,10,8,11,2,5,3,4,6,12] : Array Int).getD ((x % 13).toNat) 0

def sum (m : Table) (f : Int → Int → Int → Int → Int) : Int :=
  (m.rows.foldl (fun a (x,w,g,l) => a+f x w g l) 0) % 13

def markSquare (m : Table) : Int :=
  sum m (fun x w _ l => w*l*l*inv x)

def visibleValid (m : Table) : Bool :=
  m.rows.all (fun (x,_,_,l) => x == 1 || l != 0) &&
  (List.range 5).all (fun k => sum m (fun x w _ l => w*l*x^k) == 0) &&
  sum m (fun _ _ g l => g*l)==0 &&
  sum m (fun x _ g l => x*g*l)==0

def exceptions : List (Nat × Int × Int × Int) :=
  (meshes.filter (fun m => markSquare m==0)).map (fun m =>
    (m.id, sum m (fun x w _ l => w*l*inv x),
     sum m (fun x w _ l => w*(l*inv x)^2),
     sum m (fun x _ g l => g*l*inv x)))

theorem visibleCofactorReceipts : meshes.all visibleValid = true := by decide +kernel

/-- A nonzero visible dirt at a hidden-coordinate chart is possible
only on mesh 20. Its two weighted scalar sums are zero but the
unweighted contact with the visible defect is 10. -/
theorem onlyMarkedSquareException : exceptions = [(20,0,0,10)] := by decide +kernel

variable {F : Type} [Grind.CommRing F]

/-- Two independent actual raw zero slots with differing nonzero
dirt values cannot both fund a nominal score; indeed both vanish. -/
theorem twoDistinctDirtScores (d e w t : F)
    (split : ∀ a b : F, a*b=0 → a=0 ∨ b=0)
    (hd : d≠0) (he : e≠0) (hne : d-e≠0)
    (h1 : w*d+t*e=0) (h2 : w*d^2+t*e^2=0) : w=0 ∧ t=0 := by
  have hw : (d-e)*(w*d)=0 := by
    calc
      (d-e)*(w*d)=w*d^2+t*e^2-e*(w*d+t*e) := by grind only
      _=0 := by rw [h2,h1]; grind only
  have hw1 : w*d=0 := (split _ _ hw).resolve_left hne
  have z := (split _ _ hw1).resolve_right hd
  have ht : t*e=0 := by
    calc
      t*e = w*d+t*e-w*d := by grind only
      _ = 0 := by rw [h1,hw1]; grind only
  exact ⟨z,(split _ _ ht).resolve_right he⟩

end RKCert.ERK10MixedHiddenSquare

#print axioms RKCert.ERK10MixedHiddenSquare.visibleCofactorReceipts
#print axioms RKCert.ERK10MixedHiddenSquare.onlyMarkedSquareException
#print axioms RKCert.ERK10MixedHiddenSquare.twoDistinctDirtScores
"""
print((head+body+tail).rstrip())
