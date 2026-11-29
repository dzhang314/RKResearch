module

public import RKCert.ReviewedNative.DIRK13HermiteProbes
public import RKCert.ReviewedNative.GradedProducts
public import RKCert.ReviewedNative.SufficientGradedFlags
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Native rooted-order adapter for the real eighteen-stage repeated-pair
Hermite fold. On the low grades use the genuine normalized defects and
their physical weighted-supported zeros. On the high grades use the
shrinking new-block dual probes and the reflected output moments. -/
namespace RKResearch.Certified.Graded.DIRK13Hermite

open RKResearch FiniteRootedTree
open scoped Matrix FiniteRootedTree
variable {ι ν : Type*} [Fintype ι] [Fintype ν]

private theorem dualA {α : Type*} [Fintype α] (A : Matrix α α ℝ) (w v : α → ℝ) :
    row w (mat A v) = row (mat A.transpose w) v := by
  rw [row_apply,row_apply,mat_apply,mat_apply,←Matrix.dotProduct_transpose_mulVec A v w,
    dotProduct_comm]

private theorem dualC {α : Type*} [Fintype α] (c w v : α → ℝ) :
    row w (c*v) = row (c*w) v := by
  simp only [row_apply,dotProduct,Pi.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

abbrev moment (A : Matrix ι ι ℝ) (b : (ι → ℝ)) (j : ℕ) : (ι → ℝ) := b*(1-nodes A)^j

private theorem momentClock (A : Matrix ι ι ℝ) (b : (ι → ℝ)) (j : ℕ) (v : (ι → ℝ)) :
    row (moment A b j) (nodes A*v) = row (moment A b j) v-row (moment A b (j+1)) v := by
  rw [dualC]
  have eq : nodes A * moment A b j = moment A b j - moment A b (j+1) := by
    ext i
    simp only [moment,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.one_apply,pow_succ]
    ring
  rw [eq]
  simp

private theorem momentRec (A : Matrix ι ι ℝ) (b : (ι → ℝ)) (j k : ℕ) :
    row (moment A b (j+1)) ((nodes A)^k) =
      row (moment A b j) ((nodes A)^k)-row (moment A b j) ((nodes A)^(k+1)) := by
  have h := momentClock A b j ((nodes A)^k)
  rw [←pow_succ'] at h
  linear_combination h

/-- Paid discrete integration by parts between the original and reflected clocks. -/
theorem mixed13 (A : Matrix ι ι ℝ) (b : (ι → ℝ))
    (scalar : HasQuadratureOrder 13 b (nodes A)) (j k : ℕ) (pay : j+k+1≤12) :
    ((k+1:ℕ):ℝ)*row (moment A b (j+1)) ((nodes A)^k) =
      ((j+1:ℕ):ℝ)*row (moment A b j) ((nodes A)^(k+1)) := by
  induction j generalizing k with
  | zero =>
    have h0 := scalar k (by omega)
    have h1 := scalar (k+1) (by omega)
    rw [momentRec]
    simp only [moment,pow_zero,mul_one,Nat.zero_add,Nat.cast_one,one_mul]
    change ((k+1:ℕ):ℝ)*((b⬝ᵥ(nodes A)^k)-(b⬝ᵥ(nodes A)^(k+1))) =
      b⬝ᵥ(nodes A)^(k+1)
    push_cast at h0 h1 ⊢
    linear_combination h0-h1
  | succ j ih =>
    have h0 := ih k (by omega)
    have h1 := ih (k+1) (by omega)
    have h2 := momentRec A b j (k+1)
    rw [momentRec A b (j+1) k]
    push_cast at h0 h1 ⊢
    linear_combination h0-h1-((j:ℝ)+1)*h2

/-- Exact non-rooted fold relations and the actual low forward geometry.
`live` includes all new rows and the old copies. The low premises are
only genuine zero-model columns through size seven, at named coordinates
and against the low Hermite projection; no `HasOrder` is assumed. -/
structure FoldChecks (A : Matrix ι ι ℝ) (b : (ι → ℝ))
    (N : Matrix ν ν ℝ) (Z : (ι → ℝ) →ₗ[ℝ] (ν → ℝ)) (G H y : (ν → ℝ)) (D : ℕ→(ν → ℝ)) where
  live : ι → Prop
  weightSupport : ∀ i, ¬live i → b i=0
  lowVisible : ∀ v∈zeroSpace A 6, ∀ i, live i → v i=0
  lowExcess : ∀ v∈zeroSpace A 6, ∀ z∈P6 G H y, row z (Z v)=0
  laws : ProbeLaws N G H y
  reads : ReadLaws G H y D
  reverse : ∀ (j : ℕ), j≤5 → ∀ v : (ι → ℝ),
    row (moment A b j) (mat A v) = ((j+1:ℕ):ℝ)⁻¹*row (moment A b (j+1)) v+row (D j) (Z v)
  imageA : ∀ (v : (ι → ℝ)) (z : (ν → ℝ)), z∈P6 G H y →
    row z (Z (mat A v))=row z (mat N (Z v))
  imageC : ∀ (v : (ι → ℝ)) (z : (ν → ℝ)), z∈P6 G H y →
    row z (Z (nodes A*v))=row z ((1-y)*Z v)
  imageProduct : ∀ (u v : (ι → ℝ)), (∀ i, live i → u i=0) → ∀ z∈P6 G H y, row z (Z (u*v))=0
  scalarExcess : ∀ (d : ℕ), 6≤d → d≤12 → ∀ z∈probes G H y d,
    row z (Z ((nodes A)^d))=0
  quadrature : HasQuadratureOrder 13 b (nodes A)

namespace FoldChecks

variable {A : Matrix ι ι ℝ} {b : (ι → ℝ)} {N : Matrix ν ν ℝ} {Z : (ι → ℝ) →ₗ[ℝ] (ν → ℝ)}
    {G H y : ν → ℝ} {D : ℕ→ν → ℝ}

omit [Fintype ν] in
private theorem probe_to6 {d : ℕ} (hd : 6≤d) {z : (ν → ℝ)} (hz : z∈probes G H y d) : z∈P6 G H y :=
  probes_mono G H y (show 6≤6 by decide) hd hz

variable (C : FoldChecks A b N Z G H y D)
include C

private theorem masked {v : (ι → ℝ)} (h : ∀ i, C.live i→v i=0) (j : ℕ) :
    row (moment A b j) v=0 := by
  rw [row_apply,dotProduct]
  apply Finset.sum_eq_zero
  intro i _
  by_cases live : C.live i
  · simp only [h i live,mul_zero]
  · change (b i * (1-nodes A i)^j)*v i=0
    rw [C.weightSupport i live,zero_mul,zero_mul]

omit C in
/-- High dual annihilator: the changing probes and all affordable
reflected output moments, on the full physical array. -/
def high (_C : FoldChecks A b N Z G H y D) (d : ℕ) : Submodule ℝ (ι → ℝ) where
  carrier := {v| (∀ z∈probes G H y d, row z (Z v)=0) ∧
                         (∀ j : ℕ, d+j≤12 → row (moment A b j) v=0)}
  zero_mem' := ⟨fun z _ => by rw [map_zero,map_zero],fun _ _ => by rw [map_zero]⟩
  add_mem' := by
    intro v w hv hw
    exact ⟨fun z hz => by rw [map_add,map_add,hv.1 z hz,hw.1 z hz,zero_add],
      fun k hk => by rw [map_add,hv.2 k hk,hw.2 k hk,zero_add]⟩
  smul_mem' := by
    intro a v hv
    exact ⟨fun z hz => by rw [map_smul,map_smul,hv.1 z hz,smul_zero],
      fun k hk => by rw [map_smul,hv.2 k hk,smul_zero]⟩

@[simp] theorem mem_high {d : ℕ} {v : (ι → ℝ)} : v ∈ C.high d ↔
    (∀ z∈probes G H y d, row z (Z v)=0) ∧ (∀ j : ℕ, d+j≤12 → row (moment A b j) v=0) := Iff.rfl

private theorem lowHigh {v : (ι → ℝ)} (hv : v∈zeroSpace A 6) : v∈C.high 6 := by
  exact C.mem_high.mpr ⟨C.lowExcess v hv, fun j _ => C.masked (C.lowVisible v hv) j⟩

private theorem highA {d : ℕ} (hd : 6≤d) {v : (ι → ℝ)} (hv : v∈C.high d) : mat A v∈C.high (d+1) := by
  obtain ⟨hZ,hW⟩ := C.mem_high.mp hv
  apply C.mem_high.mpr
  constructor
  · intro z hz
    rw [C.imageA v z (probe_to6 (by omega) hz),dualA]
    exact hZ _ (C.laws.stepN d hd hz)
  · intro j hj
    rw [C.reverse j (by omega),hW (j+1) (by omega),hZ _ (C.reads.paid d j hd (by omega)),mul_zero,zero_add]

private theorem highC {d : ℕ} (hd : 6≤d) {v : (ι → ℝ)} (hv : v∈C.high d) : nodes A*v∈C.high (d+1) := by
  obtain ⟨hZ,hW⟩ := C.mem_high.mp hv
  apply C.mem_high.mpr
  constructor
  · intro z hz
    rw [C.imageC v z (probe_to6 (by omega) hz),dualC]
    exact hZ _ (C.laws.stepC d hd hz)
  · intro j hj
    rw [momentClock,hW j (by omega),hW (j+1) (by omega),sub_zero]

private theorem prodHigh {d : ℕ} (hd : 6≤d) {u v : (ι → ℝ)} (h : ∀ i, C.live i→u i=0) : u*v∈C.high d := by
  apply C.mem_high.mpr
  exact ⟨fun z hz => C.imageProduct u v h z (probe_to6 hd hz),
    fun j _ => C.masked (fun i hi => by simp [Pi.mul_apply,h i hi]) j⟩

private theorem highPrimitive {d : ℕ} (hd : 6≤d) (hp : d+1≤12) :
    ((d+1:ℕ):ℝ) • mat A ((nodes A)^d)-(nodes A)^(d+1) ∈ C.high (d+1) := by
  apply C.mem_high.mpr
  constructor
  · intro z hz
    simp only [map_sub,map_smul,smul_eq_mul]
    rw [C.imageA _ z (probe_to6 (by omega) hz),dualA,
      C.scalarExcess d hd (by omega) _ (C.laws.stepN d hd hz),
      C.scalarExcess (d+1) (by omega) hp _ hz,mul_zero,sub_zero]
  · intro j hj
    rw [map_sub,map_smul,smul_eq_mul,C.reverse j (by omega),
      C.scalarExcess d hd (by omega) _ (C.reads.paid d j hd (by omega)),add_zero]
    rw [sub_eq_zero,mul_left_comm, mixed13 A b C.quadrature j d (by omega),←mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),one_mul]

/-- Genuine low defects up to grade six, then the dual fold completion. -/
def band (d : ℕ) : Submodule ℝ (ι → ℝ) := if d≤6 then zeroSpace A d else C.high d

private theorem band_startHigh {d : ℕ} (hd : 6≤d) {v : (ι → ℝ)} (hv : v∈C.band d) : v∈C.high d := by
  by_cases eq : d=6
  · subst d
    exact C.lowHigh (by simpa only [band,show 6≤6 by decide,ite_true] using hv)
  · simpa only [band,show ¬(d≤6) by omega,ite_false] using hv

def sufficient : SufficientFlags 13 A b where
  band := C.band
  stepA := by
    intro d hd v hv
    by_cases low : d+1≤6
    · have l0 : d≤6 := by omega
      have h := mat_zeroSpace_charZero A d
        (show v∈zeroSpace A d by simpa only [band,l0,ite_true] using hv)
      change mat A v∈zeroSpace A (d+1) at h
      simpa only [band,low,ite_true] using h
    · simpa only [band,low,ite_false] using C.highA (by omega) (C.band_startHigh (by omega) hv)
  stepC := by
    intro d hd v hv
    by_cases low : d+1≤6
    · have l0 : d≤6 := by omega
      have h := diag_zeroSpace A d
        (show v∈zeroSpace A d by simpa only [band,l0,ite_true] using hv)
      change nodes A*v∈zeroSpace A (d+1) at h
      simpa only [band,low,ite_true] using h
    · simpa only [band,low,ite_false] using C.highC (by omega) (C.band_startHigh (by omega) hv)
  mulBand := by
    intro d e h v w hv hw
    by_cases low : d+e≤6
    · have ld : d≤6 := by omega
      have le : e≤6 := by omega
      simpa only [band,low,ite_true] using zeroSpace_mul
        (show v∈zeroSpace A d by simpa only [band,ld,ite_true] using hv)
        (show w∈zeroSpace A e by simpa only [band,le,ite_true] using hw)
    · change v*w∈C.band (d+e)
      rw [band,ite_eq_right low]
      by_cases ld : d≤6
      · exact C.prodHigh (by omega) (C.lowVisible v (zeroSpace_mono A ld
          (show v∈zeroSpace A d by simpa only [band,ld,ite_true] using hv)))
      · have le : e≤6 := by omega
        rw [mul_comm]
        exact C.prodHigh (by omega) (C.lowVisible w (zeroSpace_mono A le
          (show w∈zeroSpace A e by simpa only [band,le,ite_true] using hw)))
  primitive := by
    intro d hd
    by_cases low : d+1≤6
    · have h := monomialStageDefect_mem A d
      have e : monomialStageDefect A d =
          ((d+1:ℕ):ℝ) • mat A ((nodes A)^d)-(nodes A)^(d+1) := by
        ext i
        simp only [monomialStageDefect,mat_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,Pi.pow_apply]
      rw [e] at h
      simpa only [band,low,ite_true] using h
    · simpa only [band,low,ite_false] using C.highPrimitive (by omega) (by omega)
  silent := by
    intro d hd v hv
    by_cases low : d≤6
    · have h := C.masked (C.lowVisible v (zeroSpace_mono A low
          (show v∈zeroSpace A d by simpa only [band,low,ite_true] using hv))) 0
      simpa only [moment,pow_zero,mul_one] using h
    · have h := (C.mem_high.mp (show v∈C.high d by simpa only [band,low,ite_false] using hv)).2 0 (by omega)
      simpa only [moment,pow_zero,mul_one] using h
  scalar := C.quadrature

/-- All native rooted order conditions, with no assumption about higher trees. -/
theorem hasOrder : HasOrder 13 A b := C.sufficient.hasOrder

/-- The separate strict next bush gives exact order, not a premise of the fold. -/
theorem exactOrder (bad : (14:ℝ)*row b ((nodes A)^13)≠1) :
    HasOrder 13 A b ∧ ¬HasOrder 14 A b := by
  refine ⟨C.hasOrder,?_⟩
  intro h
  exact bad (h.hasQuadratureOrder 13 (by decide))

end FoldChecks
end RKResearch.Certified.Graded.DIRK13Hermite

#print axioms RKResearch.Certified.Graded.DIRK13Hermite.FoldChecks.hasOrder
#print axioms RKResearch.Certified.Graded.DIRK13Hermite.FoldChecks.exactOrder
