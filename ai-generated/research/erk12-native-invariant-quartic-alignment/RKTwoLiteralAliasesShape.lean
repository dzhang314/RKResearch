module

public import ERKLastTwoPairImage
public import RKPhysicalProfileClassIndicator

@[expose] public section

/-! # Two independently located physical aliases fill a rank-two annihilator -/
namespace RKResearch.Certified.Graded.Reverse
open Module
open scoped Matrix

noncomputable section
variable {K : Type*} [Field K] {n : ℕ}

/-- An exact ratio-free rank-two census, allowing the two earlier
representatives to coincide. -/
theorem literal_two_aliases_fill_annihilator
    (E : Submodule K (Fin (n+2) → K)) (rank : finrank K (annih E)=2)
    (x z : Fin n) (hx : ProfileEq E (pairLast n) (pairIn x))
    (hz : ProfileEq E (pairPenult n) (pairIn z)) :
    annih E = K ∙ terminalPairContrast (pairLast n) x ⊔
      K ∙ terminalPairContrast (pairPenult n) z := by
  classical
  let u := terminalPairContrast (K:=K) (pairLast n) x
  let v := terminalPairContrast (K:=K) (pairPenult n) z
  have pay (i : Fin (n+2)) (h : Fin n) (agrees : ProfileEq E i (pairIn h)) :
      terminalPairContrast (K:=K) i h∈annih E := by
    apply mem_annih.mpr
    intro w hw
    rw [row_apply,dotProduct_comm,←row_apply,terminalPairContrast,map_sub,
      row_coordinate,row_coordinate,agrees _ hw,sub_self]
  have up : u∈annih E := pay _ _ hx
  have vp : v∈annih E := pay _ _ hz
  have inc : K∙u ⊔ K∙v ≤ annih E :=
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr up)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr vp)
  have px (i : Fin n) : pairPenult n≠pairIn i := by
    intro h
    have k := i.isLt
    have q := congrArg Fin.val h
    change n=i.val at q
    omega
  have tx (i : Fin n) : pairLast n≠pairIn i := by
    intro h
    have k := i.isLt
    have q := congrArg Fin.val h
    change n+1=i.val at q
    omega
  have off : pairPenult n≠pairLast n := by
    intro h
    have e := congrArg Fin.val h
    change n=n+1 at e
    omega
  have un : u≠0 := by
    intro h
    have e := congrFun h (pairLast n)
    simp [u,terminalPairContrast,coordinate,tx x] at e
  have independent : v∉K∙u := by
    intro h
    obtain ⟨a,e⟩ := Submodule.mem_span_singleton.mp h
    have q := congrFun e (pairPenult n)
    simp [u,v,terminalPairContrast,coordinate,off,px x,px z] at q
  symm
  apply Submodule.eq_of_le_of_finrank_le inc
  rw [Submodule.finrank_sup_span_singleton independent,finrank_span_singleton un,rank]

#print axioms literal_two_aliases_fill_annihilator

end
end RKResearch.Certified.Graded.Reverse
