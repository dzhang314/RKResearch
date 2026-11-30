module

public import SDIRKSevenRepeatProgramMap
public import SDIRKSevenConcreteMixedQuotient
public import SDIRKSevenConcreteAnchorSemantics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

/-! # One finite Boolean receipt, lifted to the characteristic-zero mixed root -/
namespace RKResearch.Certified.MixedResidue

open RKResearch.FiniteFreeResidueLift
open RKResearch.Certified.Graded.SDIRKSeven.Border

noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def repeatSound : SoundConfig repeatCfg residueRoot where
  scalar := residueConfig.scalar
  prime_pos := residueConfig.prime_pos
  width_ge_two := residueConfig.width_ge_two
  rel_len := residueConfig.rel_len
  rel_val := residueConfig.rel_val

abbrev WorkRepeat (z : K) (h : mixedFactor30 z=0) :=
  Lifted repeatCfg residueRoot (evaluate z h) reduction

def repeatStart (z : K) (h : mixedFactor30 z=0) : WorkRepeat z h :=
  liftedMul repeatSound _ _
    (liftedRoot repeatSound _ _ (11*z) (rootFraction z h))
    (liftedInv repeatSound _ _ (unitDetect z h) (liftedInt repeatSound _ _ 11))

def repeatTape (z : K) (h : mixedFactor30 z=0) : List (WorkRepeat z h) :=
  @repeatGateProgram _ (liftedOps repeatSound _ _ (unitDetect z h)) (repeatStart z h)

private theorem repeatStart_exact (z : K) (h : mixedFactor30 z=0) :
    (repeatStart z h).exact=z := by
  change (11*z)*((11:Int):K)⁻¹=z
  norm_num
  field_simp

private theorem repeatTape_finite (z : K) (h : mixedFactor30 z=0) :
    (repeatTape z h).map Lifted.finite=repeatReadValues := by
  letI : Arithmetic (WorkRepeat z h) := liftedOps repeatSound _ _ (unitDetect z h)
  letI : Arithmetic Value := vOps repeatCfg
  let M : ProgramMap (WorkRepeat z h) Value :=
    ⟨Lifted.finite,fun _=>rfl,fun _ _=>rfl,fun _ _=>rfl,fun _=>rfl,fun _=>rfl⟩
  exact ProgramMap.repeatGateProgram_map M (repeatStart z h)

private theorem repeatTape_exact (z : K) (h : mixedFactor30 z=0) :
    (repeatTape z h).map Lifted.exact=@repeatGateProgram K (fieldOps K) z := by
  letI : Arithmetic (WorkRepeat z h) := liftedOps repeatSound _ _ (unitDetect z h)
  letI : Arithmetic K := fieldOps K
  let M : ProgramMap (WorkRepeat z h) K :=
    ⟨Lifted.exact,fun _=>rfl,fun _ _=>rfl,fun _ _=>rfl,fun _=>rfl,fun _=>rfl⟩
  have e := ProgramMap.repeatGateProgram_map M (repeatStart z h)
  change _ = @repeatGateProgram K (fieldOps K) (repeatStart z h).exact at e
  rw [repeatStart_exact z h] at e
  exact e

theorem repeat_values_nonzero (receipt : repeatPassed=true) (z : K) (h : mixedFactor30 z=0)
    (a : K) (mem : a∈@repeatGateProgram K (fieldOps K) z) : a≠0 := by
  rw [←repeatTape_exact z h] at mem
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp mem
  have tfin : t.finite∈repeatReadValues := by
    rw [←repeatTape_finite z h]
    exact List.mem_map.mpr ⟨t,ht,rfl⟩
  have pass : (vInv repeatCfg t.finite).passed=true := (List.all_eq_true.mp receipt) t.finite tfin
  exact exact_ne_zero_of_inverse_verified repeatSound _ _ (unitDetect z h) t pass

local instance : Arithmetic K := fieldOps K

/-- Only the three data types actually needed for injectivity: center
normalization, fixed separation, and the five true signed determinants. -/
structure RepeatedFiniteGate (z v : K) : Prop where
  center : mixedCenterT z v≠0
  sep : repeatSep (fixedReads z v (spectralCenterLeft z v) (spectralCenterRight z v))≠0
  dets : ∀ j:Fin 6,j∈testedHits→
    repeatDet z v (fixedReads z v (spectralCenterLeft z v) (spectralCenterRight z v)) j≠0

def AtomicRepeatCertificate (K : Type*) [Field K] [CharZero K] : Prop :=
  ∀ z v : K, mixedFactor30 z=0→v=mixedFiberNum z/mixedFiberDen z→RepeatedFiniteGate z v

private theorem repeat_field (z : K) :
    let v := mixedFiberNum z/mixedFiberDen z
    repeatGateProgram z =
      mixedCenterT z v ::
      repeatCore z v (fixedReads z v (spectralCenterLeft z v) (spectralCenterRight z v)) := by
  simp only [repeatGateProgram,spacing_field,divR_field,numR_field,Nat.cast_ofNat,
    centerT_field,centerL_field,centerM_field,spectralCenterLeft,spectralCenterRight]

/-- All exact logic takes the same one literal Boolean. It does not
import the optional compiler-backed certificate. -/
theorem repeated_certificate_of_literal_replay (receipt : repeatPassed=true) :
    AtomicRepeatCertificate K := by
  intro z v hz hv
  let f := fixedReads z v (spectralCenterLeft z v) (spectralCenterRight z v)
  have vals (a : K) (ha : a∈mixedCenterT z v::repeatCore z v f) : a≠0 := by
    apply repeat_values_nonzero receipt z hz
    rw [repeat_field,←hv]
    exact ha
  refine ⟨vals _ (List.mem_cons.mpr (Or.inl rfl)),vals _
    (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))),?_⟩
  intro j hj
  apply vals
  refine List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr ?_)))
  exact List.mem_map.mpr ⟨j,hj,rfl⟩

#print axioms repeat_values_nonzero
#print axioms repeated_certificate_of_literal_replay

end
end RKResearch.Certified.MixedResidue
end
