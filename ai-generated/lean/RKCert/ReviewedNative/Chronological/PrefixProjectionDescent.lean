module

public import RKCert.ReviewedNative.Chronological.AnchoredPrefixKernel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

public section

/-! # Exact projection of primitive and clock reads modulo error -/

namespace RKResearch.Certified.Graded.Chronological

section Split

variable {K E F : Type*} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup F] [Module K F]

/-- A split state projection removes no observation modulo errors
when its kernel consists of errors. The primitive read projects exactly
if the lost space is sent into errors; the clock has the displayed
correction from the lost component, with no clock-stability assumption. -/
theorem projected_reads_of_split
    (π : E →ₗ[K] F) (ι : F →ₗ[K] E) (split : π.comp ι=LinearMap.id)
    (W : Submodule K E) (B X : E →ₗ[K] E)
    (lostW : π.ker≤W) (lostB : π.ker≤W.comap B) :
    let W' := W.map π
    let B' := (π.comp B).comp ι
    let X' := (π.comp X).comp ι
    let correction := (W'.mkQ.comp (π.comp X)).comp (LinearMap.id-ι.comp π)
    ∃ L : (E ⧸ W) ≃ₗ[K] (F ⧸ W'),
      L.toLinearMap.comp W.mkQ = W'.mkQ.comp π ∧
      L.toLinearMap.comp (W.mkQ.comp B) = (W'.mkQ.comp B').comp π ∧
      L.toLinearMap.comp (W.mkQ.comp X) = (W'.mkQ.comp X').comp π + correction := by
  let W' := W.map π
  have πi (v : F) : π (ι v)=v := LinearMap.congr_fun split v
  have lost (u : E) : u-ι (π u)∈π.ker := by
    apply LinearMap.mem_ker.mpr
    rw [map_sub,πi,sub_self]
  have into : W≤W'.comap π := fun _ h => Submodule.mem_map_of_mem h
  have back : W'≤W.comap ι := by
    rintro _ ⟨u,hu,rfl⟩
    change ι (π u)∈W
    have h := W.sub_mem hu (lostW (lost u))
    rwa [sub_sub_cancel] at h
  let f := W.mapQ W' π into
  let s := W'.mapQ W ι back
  have fQ (u : E) : f (W.mkQ u)=W'.mkQ (π u) := rfl
  have sQ (v : F) : s (W'.mkQ v)=W.mkQ (ι v) := rfl
  have red (u : E) : W.mkQ (ι (π u))=W.mkQ u := by
    symm
    apply sub_eq_zero.mp
    rw [← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact lostW (lost u)
  have left : f.comp s=LinearMap.id := by
    apply LinearMap.ext
    intro v
    obtain ⟨z,rfl⟩ := W'.mkQ_surjective v
    change f (s (W'.mkQ z))=W'.mkQ z
    rw [sQ,fQ,πi]
  have right : s.comp f=LinearMap.id := by
    apply LinearMap.ext
    intro u
    obtain ⟨z,rfl⟩ := W.mkQ_surjective u
    change s (f (W.mkQ z))=W.mkQ z
    rw [fQ,sQ,red]
  let L : (E ⧸ W) ≃ₗ[K] (F ⧸ W') :=
    { __ := f
      invFun := s
      left_inv := LinearMap.congr_fun right
      right_inv := LinearMap.congr_fun left }
  refine ⟨L,LinearMap.ext fQ,?_,?_⟩
  · apply LinearMap.ext
    intro u
    change f (W.mkQ (B u)) = W'.mkQ (π (B (ι (π u))))
    rw [fQ]
    apply sub_eq_zero.mp
    rw [← map_sub,← map_sub,← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_map_of_mem (lostB (lost u))
  · apply LinearMap.ext
    intro u
    change f (W.mkQ (X u)) =
      W'.mkQ (π (X (ι (π u))))+W'.mkQ (π (X (u-ι (π u))))
    rw [fQ,map_sub,map_sub,map_sub]
    abel

end Split

section Pivot

variable {K I : Type*} [Field K]

/-- Delete a pivot coordinate after subtracting its multiple of w. -/
@[expose] noncomputable def deleteAlong (w : I → K) (p : I) :
    (I → K) →ₗ[K] ({i : I // i≠p} → K) :=
  LinearMap.funLeft K K Subtype.val -
    (LinearMap.proj p).smulRight (fun i => w i.val / w p)

/-- The fixed zero insertion for the deleted coordinate. -/
@[expose] noncomputable def insertWithout (p : I) :
    ({i : I // i≠p} → K) →ₗ[K] (I → K) :=
  extendColumn ⟨Subtype.val,Subtype.val_injective⟩

theorem deleteAlong_apply (w : I → K) (p : I) (v : I → K) (i : {i : I // i≠p}) :
    deleteAlong w p v i=v i.val-v p*(w i.val/w p) := rfl

@[simp] theorem insertWithout_pivot (p : I) (v : {i : I // i≠p} → K) :
    insertWithout p v p=0 := by
  let f : {i : I // i≠p} ↪ I := ⟨Subtype.val,Subtype.val_injective⟩
  have off : ¬∃ j, f j=p := fun ⟨j,h⟩ => j.property h
  change Function.extend f v 0 p=0
  rw [Function.extend_apply' _ _ _ off,Pi.zero_apply]

@[simp] theorem insertWithout_kept (p : I) (v : {i : I // i≠p} → K) (j : {i : I // i≠p}) :
    insertWithout p v j.val=v j :=
  Subtype.val_injective.extend_apply v 0 j

/-- The lost component is precisely the deleted error's original
pivot coefficient. This is the section used for both chronological
prefixes whenever the pivot lies in both. -/
theorem deleteAlong_split (w : I → K) (p : I) (nonzero : w p≠0) :
    let π := deleteAlong w p
    let ι := insertWithout (K := K) p
    π.comp ι=LinearMap.id ∧ π.ker=K ∙ w ∧
      ∀ v, v-ι (π v)=(v p/w p) • w := by
  intro π ι
  have split : π.comp ι=LinearMap.id := by
    apply LinearMap.ext
    intro v
    funext j
    change deleteAlong w p (insertWithout p v) j=v j
    rw [deleteAlong_apply,insertWithout_pivot,insertWithout_kept,zero_mul,sub_zero]
  have lost (v : I → K) : v-ι (π v)=(v p/w p) • w := by
    funext i
    by_cases h : i=p
    · subst i
      change v p-insertWithout p (π v) p=(v p/w p)*w p
      rw [insertWithout_pivot,sub_zero,div_mul_cancel₀ _ nonzero]
    · let j : {i : I // i≠p} := ⟨i,h⟩
      change v j.val-insertWithout p (π v) j.val=(v p/w p)*w j.val
      rw [insertWithout_kept,show π v j= v j.val-v p*(w j.val/w p) from deleteAlong_apply w p v j]
      simp only [div_eq_mul_inv]
      ring
  refine ⟨split,le_antisymm ?_ ?_,lost⟩
  · intro v hv
    have z := lost v
    rw [LinearMap.mem_ker.mp hv,map_zero,sub_zero] at z
    exact Submodule.mem_span_singleton.mpr ⟨_,z.symm⟩
  · intro v hv
    obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hv
    apply LinearMap.mem_ker.mpr
    rw [map_smul]
    suffices h : π w=0 by rw [h,smul_zero]
    funext j
    change deleteAlong w p w j=0
    rw [deleteAlong_apply,mul_comm (w p),div_mul_cancel₀ _ nonzero,sub_self]

end Pivot

end RKResearch.Certified.Graded.Chronological
