module

public import RKCert.ReviewedNative.SDIRK8LegendreActualMidpoints
public import RKCert.ReviewedNative.SDIRK8LegendreForwardDefects
public import RKCert.ReviewedNative.SDIRK8LegendreSignedDefects
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.Legendre
open RKResearch Graded CubicReads RearRead Interpolation
open scoped Matrix

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K} {g : K}

private def outerSlots : Finset (Fin 10) := {0,1,2,7,8,9}

private def liftOpening (j : Fin 3) : Fin 10 := ⟨j.val,by omega⟩

private theorem outerSlots_index :
    ∀ i : Fin 10, i∈outerSlots → ∃ j : Fin 3, i=liftOpening j ∨ i=Frame.back (liftOpening j) := by
  decide

/-- With equal opening ratios and scale +1, the original first and
last three physical pairs are reflected. The scale is identified
using only the original nonzero terminal defect and weight. -/
theorem reflected_opening_sites_of_unit_scale
    (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀ i,A i i=g) (terminal : D2 A (F.spine.node 9)≠0)
    (equalShift : F.t=F.u)
    (scaleOne : ∀ i,b i*D2 A i=signedSecond A b i) :
    ∀ j : Fin 3,
      nodes A (site F.spine.node j)+nodes A (site F.rearSites j)=1 ∧
      normalizedDefect A g (site F.spine.node j)=normalizedDefect A g (site F.rearSites j) := by
  let e := F.ends o lo ng hd
  obtain ⟨_,front⟩ := forward_defects F o lo ng hd e
  obtain ⟨_,_,lam,_,scaled,rear⟩ := reverse_defects F o lo ng hd e terminal
  have ns : signedSecond A b (F.spine.node 9)≠0 := by
    intro zero
    have eq := scaled (F.spine.node 9)
    rw [zero,mul_zero] at eq
    exact mul_ne_zero F.spine.terminal terminal eq
  have lamOne : lam=1 := by
    apply mul_right_cancel₀ ns
    calc
      lam * signedSecond A b (F.spine.node 9) =
          b (F.spine.node 9)*D2 A (F.spine.node 9) := (scaled _).symm
      _ = signedSecond A b (F.spine.node 9) := scaleOne _
      _ = 1 * signedSecond A b (F.spine.node 9) := (one_mul _).symm
  intro j
  obtain ⟨cl,cr⟩ := original_clocks F o lo ng hd e j
  constructor
  · rw [cl,cr,←equalShift]
    change (g+(j.val:K)*(g*(F.t/g)))+(1-(g+(j.val:K)*(g*(F.t/g))))=1
    ring
  · rw [front j,rear j,lamOne,one_mul,←equalShift]

variable [DecidableEq K]

/-- Six literally reflected opening stages on the equal-shift, unit
scale, all-dirty chart force exactly two original midpoint stages,
neither of which can be an opening or terminal sample site. -/
theorem actual_midpoints_equal_shift_scale_one
    (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀ i,A i i=g) (dirty : ∀ i,monomialStageDefect A 1 i≠0)
    (equalShift : F.t=F.u)
    (scaleOne : ∀ i,b i*D2 A i=signedSecond A b i) :
    (Finset.univ.filter (fun i => nodes A i=1/2)).card=2 ∧
    ∀ j : Fin 3, nodes A (site F.spine.node j)≠1/2 ∧ nodes A (site F.rearSites j)≠1/2 := by
  have sites := reflected_opening_sites_of_unit_scale F o lo ng hd (dirty _) equalShift scaleOne
  let T := outerSlots.image F.spine.node
  have six : 6≤T.card := by
    rw [show T.card=outerSlots.card from Finset.card_image_of_injOn F.spine.node.injective.injOn]
    decide
  have reflected : ∀ i∈T, ∃ j, nodes A i+nodes A j=1 ∧
      normalizedDefect A g i=normalizedDefect A g j := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp (show i∈outerSlots.image F.spine.node from hi)
    obtain ⟨j,rfl | rfl⟩ := outerSlots_index k hk
    · exact ⟨site F.rearSites j,sites j⟩
    · exact ⟨site F.spine.node j,(by rw [add_comm]; exact (sites j).1),(sites j).2.symm⟩
  refine ⟨actual_midpoint_count_of_reflected_six o F.width lo ng hd dirty T six reflected,?_⟩
  let d := normalizedDefect A g
  have eq : d=(g^2)⁻¹ • monomialStageDefect A 1 := by
    funext i
    exact div_eq_inv_mul _ _
  have pure : d∈zeroSpace A 2 := by
    rw [eq]
    exact (zeroSpace A 2).smul_mem _ (monomialStageDefect_mem A 1)
  have nz (i) : A i i≠0 := by rw [hd]; exact ng
  have live (i) : d i≠0 := div_ne_zero (dirty i) (pow_ne_zero _ ng)
  have pairs := clock_defect_pairs_injective o F.width.le lo nz pure live
  intro j
  obtain ⟨clocks,defects⟩ := sites j
  have different : site F.spine.node j≠site F.rearSites j := by
    intro h
    have eqIndex := F.spine.node.injective (show
      F.spine.node (liftOpening j)=F.spine.node (Frame.back (liftOpening j)) from h)
    have label := congrArg Fin.val eqIndex
    change j.val=9-j.val at label
    have bound := j.isLt
    omega
  have frontNot : nodes A (site F.spine.node j)≠1/2 := by
    intro hf
    have hr : nodes A (site F.rearSites j)=1/2 := by linear_combination clocks-hf
    exact different (pairs (Prod.ext (hf.trans hr.symm) defects))
  refine ⟨frontNot,?_⟩
  intro hr
  have hf : nodes A (site F.spine.node j)=1/2 := by linear_combination clocks-hr
  exact frontNot hf

end RKResearch.Certified.Graded.DepthNine.Legendre
