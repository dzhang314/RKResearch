module

public import RKCert.ReviewedNative.GradedTwoCurveSeparator
public import RKCert.ReviewedNative.SDIRK8LegendreDividedCoefficients
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.Legendre
open RKResearch FiniteRootedTree Graded MidpointFour
open scoped BigOperators Matrix

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}

/-- The genuine two scalar trace relations and pair distinctness force
every individual output weight to be live. No symmetric placement of
stages, sign, nonzero leading defect coefficient, or simple-root
assumption is needed. -/
theorem weight_ne_of_pair_equations (o : HasOrder 8 A b)
    {d : Fin s → K} (pure : d∈zeroSpace A 2) (live : ∀ i,d i≠0)
    (pairs : Function.Injective (fun i : Fin s => (nodes A i,d i)))
    (a : Fin 3 → K) (q : Fin 4 → K) (f : Fin 2 → K) (B : K)
    (quartic : ∀ j, gauss (nodes A j)=d j*(coeffEval A 2 a j+B*d j))
    (cubic : ∀ j, cubicTrace (nodes A j)=d j*(coeffEval A 3 q j+d j*coeffEval A 1 f j)) :
    ∀ i,b i≠0 := by
  intro i
  let y := nodes A i
  let w := d i
  have wLive : w≠0 := live i
  let u₀ := coeffEval A 3 (quarticDD y)
  let v₀ := coeffEval A 2 (cubicDD y)
  let h₀ : Fin s → K := (-gauss y/w) • (1 : Fin s → K)
  let k₀ : Fin s → K := (-cubicTrace y/w) • (1 : Fin s → K)
  let ux := u₀-d*coeffEval A 1 (quadraticDD a y)
  let vx := v₀-d*coeffEval A 2 (cubicFitDD q y)-(f 1) • (d*d)
  let uz := h₀-B • d
  let vz := k₀-(coeffEval A 1 f i) • d
  let sep := ux*vz-vx*uz
  let trace := u₀*k₀-v₀*h₀

  -- First pay the separator minus its scalar trace, keeping the
  -- generic product argument separate from the physical evaluations.
  have one₂ : (1:Fin s→K)∈treeSpace A 2 := Φ_mem_treeSpace A .leaf (by decide)
  have um : u₀∈treeSpace A 3 := coeffEval_mem_treeSpace A 3 (quarticDD y)
  have vm : v₀∈treeSpace A 2 := coeffEval_mem_treeSpace A 2 (cubicDD y)
  have hm : h₀∈treeSpace A 2 := (treeSpace A 2).smul_mem _ one₂
  have km : k₀∈treeSpace A 2 := (treeSpace A 2).smul_mem _ one₂
  have am : coeffEval A 1 (quadraticDD a y)∈treeSpace A 1 :=
    coeffEval_mem_treeSpace A 1 (quadraticDD a y)
  have qm : coeffEval A 2 (cubicFitDD q y)∈treeSpace A 2 :=
    coeffEval_mem_treeSpace A 2 (cubicFitDD q y)
  have sepPure : sep-trace∈zeroSpace A 6 :=
    two_curve_separator_trace_pure o (by decide) d u₀ v₀ h₀ k₀
      (coeffEval A 1 (quadraticDD a y)) (coeffEval A 2 (cubicFitDD q y))
      B (coeffEval A 1 f i) (f 1) pure um vm hm km am qm

  -- At every other actual pair both rows annihilate the difference of
  -- coordinates, so the separator vanishes there.
  have off (j : Fin s) (different : j≠i) : sep j=0 := by
    have col₁ : uz j=-(coeffEval A 2 a i)-B*(d j+w) := by
      have t := pair_divided_difference_col (gauss y) (coeffEval A 2 a i) B (d j) w wLive
        (quartic i)
      simpa only [uz,h₀,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,mul_one] using t
    have cubic_i : cubicTrace y=w*(coeffEval A 3 q i+coeffEval A 1 f i*w) := by
      simpa only [y,w,mul_comm (d i) (coeffEval A 1 f i)] using cubic i
    have cubic_j : cubicTrace (nodes A j)=d j*(coeffEval A 3 q j+coeffEval A 1 f j*d j) := by
      simpa only [mul_comm (d j) (coeffEval A 1 f j)] using cubic j
    have col₂ : vz j=-(coeffEval A 3 q i)-(coeffEval A 1 f i)*(d j+w) := by
      have t := pair_divided_difference_col (cubicTrace y) (coeffEval A 3 q i)
        (coeffEval A 1 f i) (d j) w wLive cubic_i
      simpa only [vz,k₀,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,mul_one] using t
    have row₁ : (nodes A j-y)*ux j+(d j-w)*uz j=0 := by
      rw [col₁]
      have t := pair_divided_difference_row (nodes A j) y (d j) w (gauss (nodes A j)) (gauss y)
        (coeffEval A 2 a j) (coeffEval A 2 a i) B B
        (u₀ j) (coeffEval A 1 (quadraticDD a y) j) 0
        (quarticDD_read A j y) (quadraticDD_read A j i a) (by ring)
        (quartic j) (quartic i)
      simpa only [ux,Pi.sub_apply,Pi.mul_apply,mul_zero,sub_zero] using t
    have row₂ : (nodes A j-y)*vx j+(d j-w)*vz j=0 := by
      rw [col₂]
      have t := pair_divided_difference_row (nodes A j) y (d j) w
        (cubicTrace (nodes A j)) (cubicTrace y)
        (coeffEval A 3 q j) (coeffEval A 3 q i) (coeffEval A 1 f j) (coeffEval A 1 f i)
        (v₀ j) (coeffEval A 2 (cubicFitDD q y) j) (f 1)
        (cubicDD_read A j y) (cubicFitDD_read A j i q) (affineDD_read A j i f)
        cubic_j cubic_i
      simpa only [vx,Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,pow_two,
        mul_comm (d j*d j) (f 1)] using t
    have difference : nodes A j-y≠0 ∨ d j-w≠0 := by
      by_cases c : nodes A j=y
      · refine Or.inr (sub_ne_zero.mpr ?_)
        intro z
        exact different (pairs (Prod.ext c z))
      · exact Or.inl (sub_ne_zero.mpr c)
    exact separated_pair_determinant_zero difference row₁ row₂

  -- Its remaining probe is the nonzero scalar trace integral.
  have eq : probe A b 0 sep=probe A b 0 trace := by
    apply sub_eq_zero.mp
    rw [←map_sub]
    exact probe_zeroSpace o (by decide) sepPure
  have traceEq : trace=(-cubicTrace y/w) • u₀-(-gauss y/w) • v₀ := by
    funext j
    simp only [trace,k₀,h₀,Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,
      Pi.one_apply,mul_one]
    ring
  have traceValue : probe A b 0 trace=-(1/2)/w := by
    rw [traceEq,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    change (-cubicTrace y/w)*probe A b 0 (coeffEval A 3 (quarticDD y))-
      (-gauss y/w)*probe A b 0 (coeffEval A 2 (cubicDD y))=-(1/2)/w
    rw [quarticDD_moment o y,cubicDD_moment o y]
    calc
      _ = -(cubicTrace y*(70*y^3-105*y^2+(130/3)*y-25/6)-
           gauss y*(20*y^2-20*y+11/3))/w := by ring
      _ = _ := by rw [separator_trace_identity]
  exact weight_ne_of_supported_column (A:=A) (b:=b) off (by
    rw [eq,traceValue]
    exact div_ne_zero (by norm_num) wLive)

/-- Every weight is nonzero on the all-dirty nonsingular DIRK
width-ten chart. The diagonal entries need not be equal; there is no
path, output support, ordering of scalars, or defect scale hypothesis. -/
theorem actual_output_weights_ne_of_all_dirty
    (o : HasOrder 8 A b) (width : s≤10) (lo : A.IsLowerTriangular)
    (nz : ∀ i,A i i≠0) (dirty : ∀ i,monomialStageDefect A 1 i≠0) :
    ∀ i,b i≠0 := by
  let d := monomialStageDefect A 1
  have pure : d∈zeroSpace A 2 := monomialStageDefect_mem A 1
  have pairs := clock_defect_pairs_injective o width lo nz pure dirty
  obtain ⟨a₀,a₁,a₂,B,four⟩ := quartic_factor o width lo nz pure dirty
  obtain ⟨q,f,three⟩ := cubic_trace_factor o width lo nz pure dirty
  let a : Fin 3 → K := ![a₀,a₁,a₂]
  have fourEval (i) : gauss (nodes A i)=d i*(coeffEval A 2 a i+B*d i) := by
    rw [quadratic_fit_read]
    simpa [a,d] using four i
  exact weight_ne_of_pair_equations o pure dirty pairs a q f B fourEval three

/-- The common-diagonal version for the original strict SDIRK chart. -/
theorem normalized_output_weights_ne (o : HasOrder 8 A b) (width : s≤10)
    (lo : A.IsLowerTriangular) {g : K} (ng : g≠0) (hd : ∀ i,A i i=g)
    (dirty : ∀ i,monomialStageDefect A 1 i≠0) :
    ∀ i,b i≠0 :=
  actual_output_weights_ne_of_all_dirty o width lo (fun i => (hd i).trans_ne ng) dirty

end RKResearch.Certified.Graded.DepthNine.Legendre
