module

public import RKCert.ReviewedNative.SDIRK9GradedPhysicalActions
public import RKCert.ReviewedNative.SDIRK9GradedActualValues

@[expose] public section

/-! The original coefficient labels have the prescribed seed and a
strictly block-lower nilpotent part; no individual edge is assumed live. -/
namespace RKResearch.Certified.SDIRK9Graded

open SDIRK9ThirteenPhysicalLayout QuadraticPairStage RootedTreeHalfBank BlockStrictConjugation
open scoped Matrix

set_option maxRecDepth 10000

theorem shape_codes : ∀ i j : Fin 13,height i≤height j →
    actualSymbols.A i j=(if i=j then actualSymbols.gamma else actualSymbols.nullIdx) := by decide +kernel

def scalarUnitSite : Site→Bool
  | .inl _ => true | .inr (_,k) => !k

theorem unit_codes : (∀ i : Fin 13,actualSymbols.low 1 0 i=
    (if scalarUnitSite (site i) then actualSymbols.unitIdx else actualSymbols.nullIdx)) ∧
    actualSymbols.low 1 0 13=actualSymbols.unitIdx := by decide +kernel

theorem unit_site {F : Type*} [Field F] (i : Site) :
    (if scalarUnitSite i then (1:F) else 0)=unitSlots i := by
  rcases i with j|⟨d,b⟩
  · rfl
  · cases b <;> rfl

variable {F : Type*} [Field F] {f : Nat→F}

theorem true_seed (h0 : f actualSymbols.nullIdx=0) (h1 : f actualSymbols.unitIdx=1) :
    stateEquiv (seed (S:=Fin 3) (D:=Fin 5))=lowVec actualSymbols f 1 ⟨0,by decide⟩ := by
  funext h
  induction h using Fin.lastCases with
  | last =>
    change pack physicalOrder seed (Fin.last 13)=f (actualSymbols.low 1 0 13)
    rw [pack_last,unit_codes.2,h1]
    rfl
  | cast h =>
    change pack physicalOrder seed h.castSucc=f (actualSymbols.low 1 0 h)
    rw [pack_front,unit_codes.1 h]
    change unitSlots (site h)=_
    rw [← unit_site]
    cases e : scalarUnitSite (site h) <;> simp [h0,h1]

def strictPart (D : Symbols) (f : Nat→F) : Matrix Site Site F :=
  siteStage D f-(f D.gamma) • (1 : Matrix Site Site F)

theorem decomposed (D : Symbols) (f : Nat→F) :
    (f D.gamma) • (1 : Matrix Site Site F)+strictPart D f=siteStage D f := by
  simp [strictPart]

theorem true_block_strict (h0 : f actualSymbols.nullIdx=0) :
    strict (fun i : Site => level (component i)) (strictPart actualSymbols f) := by
  intro i j h
  have hc : height (physicalOrder.symm i)≤height (physicalOrder.symm j) := by
    change level (component (physicalOrder (physicalOrder.symm i)))≤level (component (physicalOrder (physicalOrder.symm j)))
    simpa only [physicalOrder.apply_symm_apply] using h
  have code := shape_codes _ _ hc
  by_cases eq : i=j
  · subst j
    simp only [ite_true] at code
    change (siteStage actualSymbols f i i)-((f actualSymbols.gamma) • (1 : Matrix Site Site F)) i i=0
    change f (actualSymbols.A (physicalOrder.symm i) (physicalOrder.symm i)) - _=0
    simp [code]
  · have hn : physicalOrder.symm i≠physicalOrder.symm j := physicalOrder.symm.injective.ne eq
    rw [ite_eq_right hn] at code
    change f (actualSymbols.A (physicalOrder.symm i) (physicalOrder.symm j)) -
      ((f actualSymbols.gamma) • (1 : Matrix Site Site F)) i j=0
    simp [code,h0,eq]

end RKResearch.Certified.SDIRK9Graded
