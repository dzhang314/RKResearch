module

public import RKCert.ReviewedNative.SDIRK8OneTwoShallowCubic
public import RKCert.ReviewedNative.SDIRK8SevenNodalSites
public import RKCert.ReviewedNative.SDIRK8SevenNodalObstruction
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo
open ShiftedWords CubicReads RearRead FrontRead GradedPathHeight GradedPathHeight.Profile IntegerPolyRootReplay
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin (s+1)) (Fin (s+1)) K}
variable {b : Fin (s+1)→K} {g : K}

/-- The {1,2} true layout forces a zero ordinary opening scale,
even for individually silent or repeated clocks in the rear five. -/
theorem first_two_zero_scale (o : HasOrder 8 A b) (w : s+1≤10) (low : A.IsLowerTriangular)
    (nz : g≠0) (hd : ∀ i,A i i=g) (short : ∀ i,¬Steps (edgeMatrix A g) b 8 i)
    {z u v k l : Fin (s+1)} (src : (forwardProfile short).Alone 0 z)
    (one : (forwardProfile short).PairAt 1 u v) (dOne : nodes A u≠nodes A v)
    (two : (forwardProfile short).PairAt 2 k l) (dTwo : nodes A k≠nodes A l)
    (tail : Fin 5→Fin (s+1)) (sing : ∀ j,(forwardProfile short).Alone (7-j.val) (tail j)) :
    Scale A g 0 := by
  obtain ⟨B,law,necessary⟩:=first_two_cubic o w low nz hd short src one dOne tail sing
  by_cases zero : B=0
  · rwa [zero] at law
  exfalso
  obtain ⟨bz,bu,bv,_,ak⟩:=necessary zero k two.left.1 two.left.2
  obtain ⟨_,_,_,_,al⟩:=necessary zero l two.right.1 two.right.2
  let x:=shift A g k/g
  let y:=shift A g l/g
  let r:=6-x-y
  have ab (i : Fin (s+1)) : g*(1+shift A g i/g)=nodes A i:=by
    change g*(1+(nodes A i-g*1)/g)=_
    field_simp [nz]
    ring
  have neq : x≠y:=by
    intro eq
    exact dTwo ((ab k).symm.trans ((congrArg (fun t:K=>g*(1+t)) eq).trans (ab l)))
  obtain ⟨cr,prod⟩:=OmittedCubicNorm.third neq (Seven.scale_cubic_roots nz ak) (Seven.scale_cubic_roots nz al)
  obtain ⟨rt,co⟩:=Seven.suffix_sites o w low nz hd tail sing
  apply Seven.seven_nodal_impossible (g:=g) (z:=r) o.hasQuadratureOrder rt cr
  intro i live
  obtain hit|hit|⟨j,hit⟩:=Seven.support_seven src one two tail sing ⟨bz,bu,bv⟩ i live
  · subst i
    left
    have h:=OmittedCubicNorm.pair_product g x y prod (nodes A k)
    rw [show g*(1+x)=nodes A k from ab k,sub_self,zero_mul] at h
    exact h.symm
  · subst i
    left
    have h:=OmittedCubicNorm.pair_product g x y prod (nodes A l)
    rw [show g*(1+y)=nodes A l from ab l,sub_self,mul_zero] at h
    exact h.symm
  · subst i
    right
    rw [co j]
    exact List.mem_map.mpr ⟨j,(show ∀ i : Fin 5,i∈Seven.slots by decide) j,rfl⟩

end RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo
