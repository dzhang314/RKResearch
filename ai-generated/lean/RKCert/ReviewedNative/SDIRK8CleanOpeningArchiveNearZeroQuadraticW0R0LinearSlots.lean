module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0OutsideScale

@[expose] public section

/-! A pointwise certificate for the exact four-list fit. No
packed comparison or scalar value is evaluated in this interface. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP)

def QuadraticW0R0TailSlotFit (p : QuadraticTimeTapes) (k : Fin 4) (i : Fin 30) : Prop :=
  (p k).getD (i.val+3) 0=
    (quadraticW0R0OuterScale:ℤ)*quadraticW0R0SmallNumerator i k

private theorem w0_scale_getD (s : ℤ) (p : ZP) (j : ℕ) :
    (IntegerPolyRootReplay.scale s p).getD j 0=s*p.getD j 0 := by
  induction p generalizing j with
  | nil =>
    simp only [IntegerPolyRootReplay.scale,List.map_nil,List.getD_nil,mul_zero]
  | cons x xs ih =>
    cases j with
    | zero => rfl
    | succ j =>
      simpa only [IntegerPolyRootReplay.scale,List.map_cons,List.getD_cons_succ] using ih j

private theorem w0_shifted_small_slot (i : Fin 30) (k : Fin 4) :
    (quadraticW0R0ShiftedSmallTape k).getD (i.val+3) 0=quadraticW0R0SmallNumerator i k := by
  change (0::0::0::quadraticW0R0SmallTape k).getD (((i.val+1)+1)+1) 0=_
  rw [List.getD_cons_succ,List.getD_cons_succ,List.getD_cons_succ]
  simp only [quadraticW0R0SmallTape,List.getD_eq_getElem?_getD,
    List.getElem?_ofFn,dite_eq_left i.isLt,Option.getD_some]

theorem quadratic_w0_r0_linear_fit_of_slots (p : QuadraticTimeTapes)
    (len : ∀ k : Fin 4,(p k).length=33)
    (pref : ∀ (k : Fin 4) (j : Fin 3),(p k).getD j.val 0=0)
    (tail : ∀ (k : Fin 4) (i : Fin 30),QuadraticW0R0TailSlotFit p k i) :
    QuadraticW0R0LinearFit p := by
  intro k
  let q:=IntegerPolyRootReplay.scale (quadraticW0R0OuterScale:ℤ) (quadraticW0R0ShiftedSmallTape k)
  have lq : q.length=33 := by
    dsimp only [q]
    rw [IntegerPolyRootReplay.scale,List.length_map,quadratic_w0_r0_shifted_tape_length]
  change p k=q
  apply List.ext_getElem ((len k).trans lq.symm)
  intro j jp jq
  have same : (p k).getD j 0=q.getD j 0 := by
    dsimp only [q]
    rw [w0_scale_getD]
    by_cases h : j<3
    · rw [pref k ⟨j,h⟩,quadratic_w0_r0_shifted_prefix_zero k j h,mul_zero]
    · have hj : j<33 := by simpa only [len k] using jp
      let i : Fin 30:=⟨j-3,by omega⟩
      have e : i.val+3=j := by dsimp [i]; omega
      have small := w0_shifted_small_slot i k
      rw [e] at small
      rw [small]
      have c : (p k).getD (i.val+3) 0=
          (quadraticW0R0OuterScale:ℤ)*quadraticW0R0SmallNumerator i k := tail k i
      simpa only [e] using c
  simpa only [List.getD_eq_getElem?_getD,getElem?_pos (p k) j jp,
    getElem?_pos q j jq,Option.getD_some] using same

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
