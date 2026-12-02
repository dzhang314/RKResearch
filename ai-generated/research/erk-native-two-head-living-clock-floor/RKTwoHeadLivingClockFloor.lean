module

public import RKFiniteSignedClockPools
public import RKCert.ReviewedNative.NativeClockStaircase
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # A genuinely paid quadratic head mark needs three original living clocks -/
namespace RKResearch.Certified.Graded

open RKCert.OneEscape
open scoped Classical

noncomputable section

variable {K : Type*} [Field K] {s : ℕ}

/-- The extended quadratic head column cannot add a direction above
the affine head room if it is measured on at most two numerical
labels of genuine original weighted taps. -/
theorem three_living_clocks_of_paid_quadratic_head
    (b c w : Fin s → K) (U : Submodule K (Fin s → K))
    (raw : chain (diag c) U w 3 ⊓ (diag b).ker ≤ U)
    (gain : chain (diag c) U w 2 < chain (diag c) U w 3) :
    3≤(physicalWeightedClocks c (fun i=>b i*w i)).card := by
  let H := physicalWeightedClocks c (fun i=>b i*w i)
  by_contra! few
  change H.card<3 at few
  have cover : ∃ x y : K,∀ a∈H,a=x∨a=y := by
    by_cases empty : H.card=0
    · rw [Finset.card_eq_zero] at empty
      exact ⟨0,0,fun a ha=>(show False from by simpa [empty] using ha).elim⟩
    · by_cases one : H.card=1
      · obtain ⟨x,eq⟩ := Finset.card_eq_one.mp one
        exact ⟨x,x,fun _ a=>Or.inl (Finset.mem_singleton.mp (eq ▸ a))⟩
      · obtain ⟨x,y,_,eq⟩ := Finset.card_eq_two.mp (show H.card=2 by omega)
        refine ⟨x,y,fun a ha=>?_⟩
        rwa [eq,Finset.mem_insert,Finset.mem_singleton] at ha
  obtain ⟨x,y,covers⟩ := cover
  let C := diag c
  let V := chain C U w 2
  let T := chain C U w 3
  have vT : V≤T := le_sup_left
  have uV : U≤V := ((clock_chain_le_iff (T:=C) (U:=U) (w:=w) 2).mp le_rfl).1
  have wV : w∈V := by
    have h := ((clock_chain_le_iff (T:=C) (U:=U) (w:=w) 2).mp le_rfl).2 0 (by decide)
    simpa only [pow_zero,Module.End.one_eq_id,LinearMap.id_apply] using h
  have cwV : C w∈V := by
    have h := ((clock_chain_le_iff (T:=C) (U:=U) (w:=w) 2).mp le_rfl).2 1 (by decide)
    simpa only [pow_one] using h
  have c2T : (C^2) w∈T :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  let z : Fin s→K := (C^2) w-((x+y)•C w)+(x*y)•w
  have zT : z∈T := T.add_mem (T.sub_mem c2T (T.smul_mem _ (vT cwV)))
    (T.smul_mem _ (vT wV))
  have zi (i : Fin s) : z i=(c i-x)*(c i-y)*w i := by
    dsimp only [z]
    rw [pow_two,Module.End.mul_eq_comp,LinearMap.comp_apply]
    change c i*(c i*w i)-(x+y)*(c i*w i)+(x*y)*w i=_
    ring
  have z0 : z∈(diag b).ker := by
    rw [LinearMap.mem_ker]
    funext i
    change b i*z i=0
    rw [zi]
    by_cases hi : b i*w i=0
    · calc
        _ = ((c i-x)*(c i-y))*(b i*w i) := by ring
        _ = 0 := by rw [hi,mul_zero]
    · rcases covers (c i) (mem_physical_weighted_clocks.mpr ⟨i,rfl,hi⟩) with eq|eq <;> simp [eq]
  have zV : z∈V := uV (raw (Submodule.mem_inf.mpr ⟨zT,z0⟩))
  have sumV : z+((x+y)•C w)-(x*y)•w∈V :=
    V.sub_mem (V.add_mem zV (V.smul_mem _ cwV)) (V.smul_mem _ wV)
  have inV : (C^2) w∈V := by
    have e : z+((x+y)•C w)-(x*y)•w=(C^2) w := by
      funext i
      change (C^2) w i-(x+y)*(C w i)+(x*y)*w i+(x+y)*(C w i)-(x*y)*w i=(C^2) w i
      ring
    rwa [e] at sumV
  exact (not_le_of_gt gain)
    (show T≤V from sup_le le_rfl ((Submodule.span_singleton_le_iff_mem _ _).mpr inV))

#print axioms three_living_clocks_of_paid_quadratic_head

end
end RKResearch.Certified.Graded
end
