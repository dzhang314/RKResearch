module
public import SDIRKSevenSingularAdjointSquareReads
public import SDIRKSevenCardinalAffine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch RKResearch.Certified.Graded Reverse SDIRKSeven.FractionFreeSquare
open scoped Matrix BigOperators

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}

theorem clock_moments_eight (ho : HasOrder 7 A b) (k : Nat) (h : k≤6) :
    (∑ i : Fin 8,b i*(nodes A i)^k)=1/(k+1:K) := by
  have p := probe_normTree ho (clockTree k) 0 (by rw [order_clockTree]; omega)
  rw [order_clockTree,normTree_clockTree,zero_add] at p
  change (((k+1:Nat):K))*(∑ i : Fin 8,(b i*(nodes A i)^0)*(nodes A i)^k)=1 at p
  simp only [pow_zero,mul_one,Nat.cast_add,Nat.cast_one] at p
  have u : (k+1:K)≠0 := by exact_mod_cast (Nat.succ_ne_zero k)
  apply (eq_div_iff u).mpr
  linear_combination p

private theorem adj_clock_moments_eight (ho : HasOrder 7 A b) (k : Nat) (h : k≤4) :
    (∑ i : Fin 8,singularAdjoint γ A b i*(nodes A i)^k)=0 := by
  have p : normTree A (clockTree k)∈treeSpace A 4 := by
    unfold normTree
    apply (treeSpace A 4).smul_mem
    apply Φ_mem_treeSpace
    rw [order_clockTree]
    omega
  have e := mem_annih.mp (singularAdjoint_mem (γ:=γ) ho) _ p
  rw [normTree_clockTree] at e
  exact e

theorem actual_singular_adjoint_head_zero_of_live (ho : HasOrder 7 A b)
    (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (invisible : weightedSeed A b=0) (live : ∀ i : Fin 7,b i.succ≠0) :
    singularAdjoint γ A b 0=0 := by
  let g := seed γ⁻¹ A
  have e : g=coordinate (K:=K) (0:Fin 8) := by
    funext i
    refine Fin.cases ?_ (fun j=>?_) i
    · have q := (actual_front_local_reads ho ha hd hγ).seed0
      change g 0=1 at q
      simpa [coordinate] using q
    · have q := congrFun invisible j.succ
      change b j.succ*SDIRKSix.seed A j.succ=0 at q
      have sg := (mul_eq_zero.mp q).resolve_left (live j)
      have eq : g j.succ=0 := by
        change seed γ⁻¹ A j.succ=0
        rw [seed_scale]
        change (γ⁻¹)^2*SDIRKSix.seed A j.succ=0
        rw [sg,mul_zero]
      simpa [coordinate] using eq
  have hg : g∈treeSpace A 4 := by
    change seed γ⁻¹ A∈treeSpace A 4
    rw [seed_scale]
    exact (treeSpace A 4).smul_mem _ (zeroSpace_le_treeSpace _ _
      (zeroSpace_mono A (by decide : 2≤4) (SDIRKSix.seed_zero A)))
  have z := mem_annih.mp (singularAdjoint_mem (γ:=γ) ho) g hg
  rw [e,row_coordinate] at z
  exact z

/-- Positive-address clock moments at scales t and γ⁻¹; actual origin
removal is by the stated zero coefficient, not a clock assumption. -/
theorem suffix_clock_moment_read (a : Fin 8→K) (t : K) (a0 : a 0=0) (k : Nat) :
    clockMoment (fun i : Fin 7=>t*clock γ⁻¹ A i.succ) (fun i : Fin 7=>a i.succ) k=
      (t*γ⁻¹)^k*(∑ i : Fin 8,a i*(nodes A i)^k) := by
  unfold clockMoment
  rw [Fin.sum_univ_succ (fun i : Fin 8=>a i*(nodes A i)^k),a0,zero_mul,zero_add,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have e : clock γ⁻¹ A j.succ=γ⁻¹*nodes A j.succ := congrFun (clock_scale γ⁻¹ A) j.succ
  change a j.succ*(t*clock γ⁻¹ A j.succ)^k=_
  rw [e,←mul_assoc,mul_pow]
  ring

/-- Native payment of the scalar square used in the seven-site singular
rear A arithmetic. Supports may have clock collisions; all old weights
except the first are live, and the finite branch must pay nonzero rear
kappa and the clock scale t. The prescribed head advance values are
then bound by actual_singular_front_advance. -/
theorem actual_suffix_singular_square
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ)
    (hγ : γ≠0) (invisible : weightedSeed A b=0) (b0 : b 0=0)
    (live : ∀ i : Fin 7,b i.succ≠0)
    (kr : arithmeticKappa (rearFirstGap γ A)≠0) {t : K} (ht : t≠0) :
    let X (i : Fin 7) := t*clock γ⁻¹ A i.succ
    let D := clockDen X
    let W := clockCardinal (t*γ⁻¹) X
    let phi (i : Fin 7) := singularFrontAdvance γ A i.succ
    let R (i : Fin 7) := (X 6-X i)*(-arithmeticKappa (rearFirstGap γ A)*W 5)+(X i-X 5)*(-W 6)
    squareGate X D W phi R 0 1=0 := by
  intro X D W phi R
  let r (i : Fin 7) := singularAdjoint γ A b i.succ
  let w (i : Fin 7) := b i.succ
  have rv := actual_singular_adjoint_head_zero_of_live ho ha hd hγ invisible live
  have mom (k : Fin 7) : clockMoment X w k.val=(t*γ⁻¹)^k.val/(k.val+1:K) := by
    rw [suffix_clock_moment_read b t b0,clock_moments_eight ho _ (by omega : k.val≤6)]
    ring
  have ar (k : Fin 5) : clockMoment X r k.val=0 := by
    rw [suffix_clock_moment_read (singularAdjoint γ A b) t rv,
      adj_clock_moments_eight ho _ (by omega : k.val≤4),mul_zero]
  have cr (i) : W i=D i*w i := (clockDen_mul_weight (t*γ⁻¹) X w mom i).symm
  let m5 := clockMoment X r 5
  let m6 := clockMoment X r 6
  let s := ∑ j : Fin 7,X j
  have art (i) : D i*r i=(m6-s*m5)+m5*X i := by
    change clockDen X i*r i=_
    rw [clockDen_mul_adjoint X r ar]
    dsimp [m5,m6,s]
    ring
  obtain ⟨a,d,aff⟩ := actual_weighted_singular_advance_affine ho ha hd hγ kr
  have fl (i : Fin 7) : w i*phi i=r i*(a+(d/t)*X i) := by
    change b i.succ*singularFrontAdvance γ A i.succ=_
    rw [aff]
    change r i*(a+d*clock γ⁻¹ A i.succ)=r i*(a+(d/t)*(t*clock γ⁻¹ A i.succ))
    rw [←mul_assoc,div_mul_cancel₀ d ht]
  have paid := actual_singular_advance_square ho hγ
  rw [Fin.sum_univ_succ,b0,zero_mul,zero_add] at paid
  have fin := squareGate_eq_zero X D W w phi r 0 1 5 6 (m6-s*m5) m5 a (d/t) cr art fl paid
  have rs : r 5= -arithmeticKappa (rearFirstGap γ A)*w 5 :=
    (actual_singular_adjoint_terminal ho ha hd hγ).1
  have rt : r 6= -w 6 := (actual_singular_adjoint_terminal ho ha hd hγ).2
  have RS : D 5*r 5= -arithmeticKappa (rearFirstGap γ A)*W 5 := by rw [rs,cr]; ring
  have RT : D 6*r 6= -W 6 := by rw [rt,cr]; ring
  have matchR : terminalNumerator X (fun i=>D i*r i) 5 6=R := by
    funext i
    change (X 6-X i)*(D 5*r 5)+(X i-X 5)*(D 6*r 6)=R i
    rw [RS,RT]
  rwa [matchR] at fin

#print axioms actual_suffix_singular_square
end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end

