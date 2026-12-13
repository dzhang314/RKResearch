module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2BareChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2TargetRead
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0LinearSlots
import Mathlib.Tactic.Ring

@[expose] public section

/-! Pointwise-to-list certificate for the original r2 target
with the constant factor outside Packing, 29 slots per radical
limb. No concrete comparison is closed in this interface. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (eval_scale)

def QuadraticW0R2LinearFit (p : QuadraticTimeTapes) : Prop :=
  ∀ k : Fin 4,p k=IntegerPolyRootReplay.scale (quadraticW0R2OuterScale:ℤ) (quadraticW0R2SmallTape k)

def QuadraticW0R2LinearSlotFit (p : QuadraticTimeTapes) (k : Fin 4) (i : Fin 29) : Prop :=
  (p k).getD i.val 0=(quadraticW0R2OuterScale:ℤ)*quadraticW0R2SmallNumerator i k

private theorem r2_small_slot (i : Fin 29) (k : Fin 4) :
    (quadraticW0R2SmallTape k).getD i.val 0=quadraticW0R2SmallNumerator i k := by
  simp only [quadraticW0R2SmallTape,List.getD_eq_getElem?_getD,List.getElem?_ofFn,
    dite_eq_left i.isLt,Option.getD_some]

theorem quadratic_w0_r2_linear_fit_of_slots (p : QuadraticTimeTapes)
    (len : ∀ k : Fin 4,(p k).length=29)
    (slots : ∀ (k : Fin 4) (i : Fin 29),QuadraticW0R2LinearSlotFit p k i) :
    QuadraticW0R2LinearFit p := by
  intro k
  let q:=IntegerPolyRootReplay.scale (quadraticW0R2OuterScale:ℤ) (quadraticW0R2SmallTape k)
  have lq : q.length=29 := by
    dsimp only [q]
    rw [IntegerPolyRootReplay.scale,List.length_map,quadratic_w0_r2_small_tape_length]
  change p k=q
  apply List.ext_getElem ((len k).trans lq.symm)
  intro j jp jq
  have hj : j<29 := by simpa only [len k] using jp
  let i : Fin 29:=⟨j,hj⟩
  have same : (p k).getD j 0=q.getD j 0 := by
    dsimp only [q]
    rw [w0_scale_getD]
    have h : (quadraticW0R2SmallTape k).getD j 0=quadraticW0R2SmallNumerator i k :=
      r2_small_slot i k
    rw [h]
    exact slots k i
  simpa only [List.getD_eq_getElem?_getD,getElem?_pos (p k) j jp,
    getElem?_pos q j jq,Option.getD_some] using same

theorem quadratic_w0_r2_linear_tape_read {R : Type*} [CommRing R] (t z : R)
    (p : QuadraticTimeTapes) (fit : QuadraticW0R2LinearFit p) :
    quadraticTapeRead t z p=
      ((quadraticW0R2OuterScale:ℤ):R)*quadraticTapeRead t z quadraticW0R2SmallTape := by
  have h (k : Fin 4) := fit k
  simp only [quadraticTapeRead,h,eval_scale]
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
