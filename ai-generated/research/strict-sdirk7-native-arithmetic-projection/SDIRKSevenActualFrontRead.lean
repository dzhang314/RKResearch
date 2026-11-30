module
public import SDIRKSevenScalarProjection
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch
open scoped Matrix BigOperators

noncomputable section

variable {K : Type*} [Field K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8 → K} {γ : K}

private theorem physical_row₂ {M : Matrix (Fin 8) (Fin 8) K}
    (hm : M.IsLowerTriangular) (hd : ∀ i, M i i=1) (x : Fin 8 → K) :
    mat M x 2=M 2 0*x 0+M 2 1*x 1+x 2 := by
  change (∑ j : Fin 8, M 2 j*x j) = _
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  change M 2 0*x 0+(M 2 1*x 1+(M 2 2*x 2+
    ∑ j : Fin 5, M 2 j.succ.succ.succ*x j.succ.succ.succ)) = _
  have z : (∑ j : Fin 5, M 2 j.succ.succ.succ*x j.succ.succ.succ)=0 := by
    apply Finset.sum_eq_zero
    intro j _
    have ht : (2:Fin 8)<j.succ.succ.succ := by
      change 2<j.val+1+1+1
      omega
    rw [@hm (2:Fin 8) j.succ.succ.succ ht,zero_mul]
  rw [hd,z,add_zero,one_mul]
  ring

/-- Rescale the existing paid cubic seed-clock law to unit diagonal on the
literal tableau. This is not an assumption of ordinary order on `z • A`. -/
theorem normalized_seed_clock (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i, A i i=γ) (hγ : γ≠0) (i : Fin 8) :
    (clock γ⁻¹ A i-1)*seed γ⁻¹ A i =
      seed γ⁻¹ A 1*(mat (γ⁻¹ • A) (seed γ⁻¹ A) i-seed γ⁻¹ A i) := by
  let z := γ⁻¹
  let g := SDIRKSix.seed A
  have hz : z*γ=1 := inv_mul_cancel₀ hγ
  have h3 : z^3*γ=z^2 := by
    calc
      _ = z^2*(z*γ) := by ring
      _ = _ := by rw [hz,mul_one]
  have h5 : z^5*γ^2=z^3 := by
    calc
      _ = z^3*(z*γ)^2 := by ring
      _ = _ := by rw [hz,one_pow,mul_one]
  have e := congrFun (cubic_seed_clock ho ha hd hγ) i
  change γ^2*(nodes A i*g i-γ*g i)=g 1*(mat A g i-γ*g i) at e
  have m : mat (z • A) (seed z A)=z^3 • mat A g := by
    simp only [seed_scale,mat_apply,Matrix.smul_mulVec,Matrix.mulVec_smul,smul_smul,g]
    rw [show (z^2)*z=z^3 by ring]
  have hN : mat (z • A) (seed z A) i-seed z A i=z^3*(mat A g i-γ*g i) := by
    rw [m]
    simp only [seed_scale,Pi.smul_apply,smul_eq_mul]
    change z^3*mat A g i-z^2*g i=_
    calc
      _ = z^3*mat A g i-(z^3*γ)*g i := by rw [h3]
      _ = _ := by ring
  change (clock z A i-1)*seed z A i = seed z A 1*(mat (z • A) (seed z A) i-seed z A i)
  calc
    _ = z^3*(nodes A i*g i-γ*g i) := by
      simp only [clock_scale,seed_scale,Pi.smul_apply,smul_eq_mul]
      change (z*nodes A i-1)*(z^2*g i)=_
      rw [←hz]
      ring
    _ = z^5*(γ^2*(nodes A i*g i-γ*g i)) := by rw [←mul_assoc,h5]
    _ = z^5*(g 1*(mat A g i-γ*g i)) := by rw [e]
    _ = _ := by
      rw [hN]
      simp only [seed_scale,Pi.smul_apply,smul_eq_mul]
      change _=(z^2*g 1)*(z^3*(mat A g i-γ*g i))
      ring

/-- Obtain the complete physical forward A-read from `HasOrder` and the
literal arithmetic clock progression. Once that progression is known, no
first or third seed read, and no middle-tap identity, is an extra premise. -/
theorem actual_front_arithmetic_read (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i, A i i=γ) (hγ : γ≠0) {u : K} (hu : u≠0)
    (hc : ∀ i : Fin 3, clock γ⁻¹ A (frontStage i)=localClock u i) :
    ArithmeticRead u ((γ⁻¹ • A) 2 1) (fun i => seed γ⁻¹ A (frontStage i)) := by
  let z := γ⁻¹
  let B := z • A
  let r := B 2 1
  have ht : B.IsLowerTriangular := by
    intro i j e
    change z*A i j=0
    rw [@ha i j e,mul_zero]
  have hdB (i : Fin 8) : B i i=1 := by
    change z*A i i=1
    rw [hd i]
    exact inv_mul_cancel₀ hγ
  have a₀ : frontStage (0:Fin 3)=0 := by decide
  have a₁ : frontStage (1:Fin 3)=1 := by decide
  have a₂ : frontStage (2:Fin 3)=2 := by decide
  have c₀ : nodes B 0=1 := clock₀ ht hdB
  have c₁ : nodes B 1=1+u := by
    have e := hc 1
    change nodes B (frontStage (1:Fin 3)) = 1+((1:Fin 3).val:K)*u at e
    rw [a₁,show ((1:Fin 3).val:K)=1 by norm_num,one_mul] at e
    exact e
  have c₂ : nodes B 2=1+2*u := by
    have e := hc 2
    change nodes B (frontStage (2:Fin 3)) = 1+((2:Fin 3).val:K)*u at e
    rw [a₂,show ((2:Fin 3).val:K)=2 by norm_num] at e
    exact e
  have t₁ : B 1 0=u := by
    have e := clock₁ ht hdB
    linear_combination c₁-e
  have hsum : B 2 0+r=2*u := by
    have e := physical_row₂ ht hdB (1:Fin 8 → K)
    change nodes B 2 = B 2 0*(1:K)+r*(1:K)+1 at e
    linear_combination c₂-e
  have old : B 2 0=2*u-r := eq_sub_of_add_eq hsum
  have g₀ : SDIRKSix.seed B 0=1 := by rw [seed₀ ht hdB,one_pow]
  have g₁ : SDIRKSix.seed B 1=arithmeticKappa u := by
    rw [seed₁ ht hdB,t₁]
    unfold arithmeticKappa
    ring
  have g₂ : SDIRKSix.seed B 2=arithmeticKappa (2*u)+2*u*r := by
    change 2*mat B (nodes B) 2-nodes B 2*nodes B 2=_
    rw [physical_row₂ ht hdB,c₀,c₁,c₂,old]
    unfold arithmeticKappa
    change 2*((2*u-r)*1+r*(1+u)+(1+2*u))-(1+2*u)*(1+2*u)=_
    ring
  have advance : mat B (SDIRKSix.seed B) 2-SDIRKSix.seed B 2=
      2*u+r*(arithmeticKappa u-1) := by
    rw [physical_row₂ ht hdB,g₀,g₁,old]
    change (2*u-r)*1+r*arithmeticKappa u+SDIRKSix.seed B 2-SDIRKSix.seed B 2=_
    ring
  have law := normalized_seed_clock ho ha hd hγ 2
  change (nodes B 2-1)*SDIRKSix.seed B 2 = SDIRKSix.seed B 1*
    (mat B (SDIRKSix.seed B) 2-SDIRKSix.seed B 2) at law
  rw [advance,c₂,g₂,g₁] at law
  have htap : arithmeticD u*r=2*u*(3*u-2) := by
    have e : u*(arithmeticD u*r-2*u*(3*u-2))=0 := by
      unfold arithmeticD arithmeticKappa at *
      linear_combination law
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hu)
  refine ⟨htap,?_,?_,?_⟩
  · change SDIRKSix.seed B (frontStage 0)=1; rwa [a₀]
  · change SDIRKSix.seed B (frontStage 1)=_; rwa [a₁]
  · change SDIRKSix.seed B (frontStage 2)=_; rwa [a₂]

variable [CharZero K]

/-- Form the exact doubled scalar obstruction without assuming any forward
seed or tap read. The still separate scalar rear chronology and the six
nonzero seed guards are explicit inputs, and the clocks are the literal
arithmetic reads on the eight original rows. -/
theorem actual_certificate_projection_of_rear_read
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i, A i i=γ) (hγ : γ≠0)
    (hb : ∀ i, b i≠0) {u v rR : K} (hu : u≠0) (hv : v≠0)
    (hF : ∀ i : Fin 3, clock γ⁻¹ A (frontStage i)=localClock u i)
    (hR : ∀ i : Fin 3, clock γ⁻¹ A (rearStage i)=γ⁻¹-1-(i.val:K)*v)
    (gF : ∀ i, seed γ⁻¹ A (frontStage i)≠0) (gR : ∀ i, seed γ⁻¹ A (rearStage i)≠0)
    (r : ArithmeticRead v rR (fun i => (endScale γ⁻¹ A)⁻¹ * seed γ⁻¹ A (rearStage i))) :
    certificateD 0 γ⁻¹ u v*certificateD 1 γ⁻¹ v u+
      certificateD 1 γ⁻¹ u v*certificateD 0 γ⁻¹ v u=0 := by
  have banks := literalBanks_of_arithmetic u v hu hv hF hR gF gR
  have face : ArithmeticFace γ⁻¹ u v ((γ⁻¹ • A) 2 1) rR A :=
    ⟨hu,hv,hF,hR,actual_front_arithmetic_read ho ha hd hγ hu hF,r⟩
  exact actual_certificate_projection_zero ho ha (fun i => hd i ▸ hγ) hb banks face

#print axioms normalized_seed_clock
#print axioms actual_front_arithmetic_read
#print axioms actual_certificate_projection_of_rear_read

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
