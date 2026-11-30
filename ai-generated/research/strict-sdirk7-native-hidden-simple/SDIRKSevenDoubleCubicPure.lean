module
public import SDIRKSevenCubicPureMoments
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch RKResearch.Certified.Graded FiniteRootedTree
open scoped Matrix

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}

omit [CharZero K] in
lemma front_head₃ (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (f : Fin 8→K) :
    mat A f 3=A 3 0*f 0+A 3 1*f 1+A 3 2*f 2+γ*f 3 := by
  change (∑ j : Fin 8, A 3 j*f j)=_
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
  change A 3 0*f 0+(A 3 1*f 1+(A 3 2*f 2+(A 3 3*f 3+
    ∑ j : Fin 4,A 3 j.succ.succ.succ.succ*f j.succ.succ.succ.succ)))=_
  have z : (∑ j : Fin 4,A 3 j.succ.succ.succ.succ*f j.succ.succ.succ.succ)=0 := by
    apply Finset.sum_eq_zero
    intro j _
    have h : (3:Fin 8)<j.succ.succ.succ.succ := by change 3<j.val+1+1+1+1; omega
    rw [@ha (3:Fin 8) j.succ.succ.succ.succ h,zero_mul]
  rw [hd,z,add_zero]
  ring

omit [CharZero K] in
/-- A raw linear clone relation, not mere equality of the clocks. -/
theorem no_width_eight_literal_clone (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hn : ∀ i,A i i≠0) {i j : Fin 8} (no : i≠j)
    (tap : ∀ f : Fin 8→K, f i=f j → mat A f i=mat A f j) : False := by
  have same : ∀ t : FiniteRootedTree, Φ t A i=Φ t A j := by
    intro t
    induction t with
    | leaf => rfl
    | butcherProduct r s hr hs =>
      change Φ r A i*mat A (Φ s A) i=Φ r A j*mat A (Φ s A) j
      rw [hr,tap (Φ s A) hs]
  let L := (LinearMap.proj i : (Fin 8→K)→ₗ[K] K)-LinearMap.proj j
  have p : treeSpace A 5≤L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,_,rfl⟩
    exact sub_eq_zero.mpr (same t)
  rw [grade_five_top ho ha hn] at p
  let e : Fin 8→K := Pi.single i 1
  have h := LinearMap.mem_ker.mp (p (show e∈(⊤:Submodule K (Fin 8→K)) from trivial))
  change e i-e j=0 at h
  simp [e,Ne.symm no] at h

def hiddenW (u x : K) : K := u-1+(2-u)*x
def hiddenU (u x : K) : K := (x-1)*(x-1-u)
def hiddenJW (u x : K) : K := (u-1)*x+(2-u)*x^2/2
def hiddenJU (u x : K) : K := x^3/3-(2+u)*x^2/2+(1+u)*x

def pureFourthPolynomial (u a : K) : K :=
  (2*u^2-4*u-1)*a^2+(-12*u^2+21*u+6)*a+6*u^2-9*u-3

/-- The two actual early pure rows force the remaining head contact;
this includes proving the pair of physical rows cannot have equal clocks. -/
theorem actual_double_cubic_pure_contact (ho : HasOrder 7 A b)
    (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (p₂ : CubicPureAt A 2) (p₃ : CubicPureAt A 3) :
    pureThirdPolynomial (frontFirstGap γ A)=0 ∧
    pureFourthPolynomial (frontFirstGap γ A) (clock γ⁻¹ A 3)=0 := by
  let z := γ⁻¹
  let B := SDIRKSix.scaleTable z A
  let x := nodes B
  let g := SDIRKSix.seed B
  let u := frontFirstGap γ A
  let y := 1+2*u
  let a := x 3
  let p := B 3 2
  obtain ⟨phase,_,cubic⟩ := actual_hidden_third_arithmetic ho ha hd hγ p₂
  have u0 : u≠0 := (actual_front_local_reads ho ha hd hγ).first_ne
  have tr : B.IsLowerTriangular := by
    intro i j h
    change z*A i j=0
    rw [@ha i j h,mul_zero]
  have dg (i) : B i i=1 := by
    change z*A i i=1
    rw [hd,inv_mul_cancel₀ hγ]
  have x0 : x 0=1 := front_bank_clock₀ ha hd hγ
  have x1 : x 1=1+u := front_bank_clock₁ ha hd hγ
  have x2 : x 2=y := (front_bank_clock₂ hγ).trans (by rw [phase.third])
  have g0 : g 0=1 := (actual_front_local_reads ho ha hd hγ).seed0
  have g1 : g 1=arithmeticKappa u := (actual_front_local_reads ho ha hd hγ).seed1
  have g2 : g 2=0 := (cubic_pure_scaled_seed_advance ho hγ 2 p₂).1
  obtain ⟨g3,Ng3⟩ := cubic_pure_scaled_seed_advance ho hγ 3 p₃
  change g 3=0 at g3
  change mat B g 3=0 at Ng3
  have cancel : B 3 0*g 0+B 3 1*g 1=0 := by
    simpa [front_head₃ tr dg,g2,g3] using Ng3
  have W0 : hiddenW u (x 0)=g 0 := by rw [x0,g0]; unfold hiddenW; ring
  have W1 : hiddenW u (x 1)=g 1 := by rw [x1,g1]; unfold hiddenW arithmeticKappa; ring
  have U0 : hiddenU u (x 0)=0 := by rw [x0]; unfold hiddenU; ring
  have U1 : hiddenU u (x 1)=0 := by rw [x1]; unfold hiddenU; ring
  have Uy : hiddenU u y=2*u^2 := by dsimp [y,hiddenU]; ring
  have wr : mat B (fun i=>hiddenW u (x i)) 3=hiddenJW u a := by
    have q := cubic_pure_scaled_quadrature 3 p₃ z (u-1) (2-u) 0
    simpa [x,B,a,hiddenW,hiddenJW] using q
  have ur (i : Fin 8) (h : CubicPureAt A i) :
      mat B (fun j=>hiddenU u (x j)) i=hiddenJU u (x i) := by
    have q := cubic_pure_scaled_quadrature i h z (1+u) (-(2+u)) 1
    have e : (fun j=>hiddenU u (x j))=fun j=>(1+u)+(-(2+u))*x j+1*(x j)^2 := by
      funext j
      unfold hiddenU
      ring
    rw [e]
    change mat B (fun j=>(1+u)+(-(2+u))*x j+1*(x j)^2) i=
      (x i)^3/3-(2+u)*(x i)^2/2+(1+u)*x i
    change mat B (fun j=>(1+u)+(-(2+u))*x j+1*(x j)^2) i=
      (1+u)*x i+(-(2+u))*(x i)^2/2+1*(x i)^3/3 at q
    rw [q]
    ring
  have E1 : p*hiddenW u y=hiddenJW u a-hiddenW u a := by
    rw [front_head₃ tr dg,W0,W1,x2,cancel,zero_add,one_mul] at wr
    change p*hiddenW u y+hiddenW u a=hiddenJW u a at wr
    linear_combination wr
  have E2 : p*hiddenU u y=hiddenJU u a-hiddenU u a := by
    have q := ur 3 p₃
    rw [front_head₃ tr dg,U0,U1,x2,mul_zero,mul_zero,zero_add,zero_add,one_mul] at q
    change p*hiddenU u y+hiddenU u a=hiddenJU u a at q
    linear_combination q
  have Y : a≠y := by
    intro j
    have q := ur 2 p₂
    rw [front_head₂ tr dg,U0,U1,x2,mul_zero,mul_zero,zero_add,zero_add,one_mul] at q
    rw [j,←q,sub_self,Uy] at E2
    have p0 : p=0 := (mul_eq_zero.mp E2).resolve_right (mul_ne_zero (by norm_num) (pow_ne_zero 2 u0))
    have s0 : B 3 0+B 3 1=B 2 0+B 2 1 := by
      have s2 := front_head₂ tr dg (1:Fin 8→K)
      have s3 := front_head₃ tr dg (1:Fin 8→K)
      change x 2=B 2 0*1+B 2 1*1+1*1 at s2
      change a=B 3 0*1+B 3 1*1+p*1+1*1 at s3
      rw [x2] at s2
      rw [j,p0] at s3
      linear_combination s2-s3
    have s1 : B 3 0+B 3 1*(1+u)=B 2 0+B 2 1*(1+u) := by
      have s2 := cubic_pure_scaled_quadrature 2 p₂ z 0 1 0
      have s3 := cubic_pure_scaled_quadrature 3 p₃ z 0 1 0
      have d2 : mat B x 2=(x 2)^2/2 := by simpa [B,x] using s2
      have d3 : mat B x 3=(x 3)^2/2 := by simpa [B,x] using s3
      rw [front_head₂ tr dg,x0,x1,x2] at d2
      rw [front_head₃ tr dg,x0,x1,x2] at d3
      change B 3 0*1+B 3 1*(1+u)+p*y+1*a=a^2/2 at d3
      rw [j,p0] at d3
      linear_combination d3-d2
    have b31 : B 3 1=B 2 1 := sub_eq_zero.mp ((mul_eq_zero.mp
      (show u*(B 3 1-B 2 1)=0 from by linear_combination s1-s0)).resolve_left u0)
    have b30 : B 3 0=B 2 0 := by linear_combination s0-b31
    have a31 : A 3 1=A 2 1 := mul_left_cancel₀ (inv_ne_zero hγ) b31
    have a30 : A 3 0=A 2 0 := mul_left_cancel₀ (inv_ne_zero hγ) b30
    have a32 : A 3 2=0 := (mul_eq_zero.mp p0).resolve_left (inv_ne_zero hγ)
    apply no_width_eight_literal_clone ho ha (fun i=>hd i ▸ hγ) (by decide : (3:Fin 8)≠2)
    intro f eq
    simp only [front_head₃ ha hd,front_head₂ ha hd,a31,a30,a32,zero_mul,add_zero,eq]
  have eq : hiddenW u y*(hiddenJU u a-hiddenU u a)-
      hiddenU u y*(hiddenJW u a-hiddenW u a)=0 := by
    rw [←E1,←E2]
    ring
  have poly : 6*(hiddenW u y*(hiddenJU u a-hiddenU u a)-
      hiddenU u y*(hiddenJW u a-hiddenW u a)) + 2*(a-y)*pureFourthPolynomial u a=
      a^2*pureThirdPolynomial u := by
    dsimp [y,hiddenW,hiddenU,hiddenJW,hiddenJU,pureFourthPolynomial,pureThirdPolynomial]
    ring
  rw [eq,cubic,mul_zero,zero_add,mul_zero] at poly
  exact ⟨cubic,(mul_eq_zero.mp poly).resolve_left (mul_ne_zero (by norm_num) (sub_ne_zero.mpr Y))⟩

#print axioms no_width_eight_literal_clone
#print axioms actual_double_cubic_pure_contact
end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
