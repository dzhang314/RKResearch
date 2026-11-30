module

public import Init

/-! The sixteen ordered common-root choices in the nine-clock collar.
The product over the full characteristic-zero orbit is discussed in the note. -/

@[expose] public section
namespace RKResearch.ERK10SingleGhostNinePatterns
private def roots : List Nat := [6,8,30,32]
private def hroots : List Nat := 0::roots
private def lob (x : Nat) := (5*x^4+27*x^3+19*x^2+23*x+1)%37
private def rest (p a x : Nat) :=
  (hroots.filter (fun b => b != p && b != a)).foldl (fun z b => (z*(x+37-b))%37) 1
private def entry (p a : Nat) :=
  if a==p then 1 else (rest p a p+4*rest p a ((19*p)%37))%37
private def product :=
  roots.foldl (fun z p => hroots.foldl (fun v a => (v*entry p a)%37) z) 1

theorem split37 : (List.range 37).filter (fun x => lob x == 0) = roots := by decide
theorem allSixteen37 : product = 7 := by decide
end RKResearch.ERK10SingleGhostNinePatterns
#print axioms RKResearch.ERK10SingleGhostNinePatterns.split37
#print axioms RKResearch.ERK10SingleGhostNinePatterns.allSixteen37
