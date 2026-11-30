module
public import SDIRKSevenActualFrontRead
public import SDIRKSevenRearPaid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Exact literal reflected arithmetic read of a strict SDIRK7 tableau

The reversed matrix is just concrete normalized adjoint-action data;
we do not assume or use its ordinary RK order. -/

namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch
open SDIRKSix (coord row_coord diag_coord)
open scoped Matrix BigOperators

noncomputable section

variable {K : Type*} [Field K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8 → K} {γ : K}

/-- The entries of the normalized reflected action in reverse chronology
are exactly the weighted transpose of the literal original entries. -/
def rearTableau (z : K) (A : Matrix (Fin 8) (Fin 8) K) (b : Fin 8 → K) :
    Matrix (Fin 8) (Fin 8) K :=
  fun i j => z*A j.rev i.rev*b j.rev/b i.rev

theorem rearTableau_action (z : K) (A : Matrix (Fin 8) (Fin 8) K)
    (b f : Fin 8 → K) (i : Fin 8) :
    mat (rearTableau z A b) (fun j => f j.rev) i =
      (z/b i.rev)*mat A.transpose (diag b f) i.rev := by
  simp only [mat_apply, Matrix.mulVec, dotProduct, rearTableau,
    Matrix.transpose_apply, diag_apply, Finset.mul_sum]
  apply Fintype.sum_equiv Fin.revPerm
  intro j
  simp only [Fin.revPerm_apply,div_eq_mul_inv]
  ring

theorem rearTableau_lower (ha : A.IsLowerTriangular) (z : K) :
    (rearTableau z A b).IsLowerTriangular := by
  intro i j h
  change z*A j.rev i.rev*b j.rev/b i.rev=0
  rw [@ha j.rev i.rev (Fin.rev_lt_rev.mpr h),mul_zero,zero_mul,zero_div]

theorem rearTableau_diagonal (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (hb : ∀ i,b i≠0) (i : Fin 8) : rearTableau γ⁻¹ A b i i=1 := by
  change γ⁻¹*A i.rev i.rev*b i.rev/b i.rev=1
  rw [hd,inv_mul_cancel₀ hγ,one_mul,div_self (hb i.rev)]

theorem actual_adjoint_clock (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hn : ∀ i,A i i≠0) (i : Fin 8) :
    mat A.transpose b i=b i*reflectedClock A i := by
  have e := LinearMap.congr_fun (adjoint_exact ho ha hn) (coord i)
  change row b (mat A (coord i))+row b (diag (nodes A) (coord i))-row b (coord i)=0 at e
  rw [←transpose_at_coord,diag_coord,map_smul,smul_eq_mul,row_coord] at e
  change _=b i*(1-nodes A i)
  linear_combination e

theorem rearTableau_clock (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hn : ∀ i,A i i≠0) (hb : ∀ i,b i≠0) (z : K) :
    nodes (rearTableau z A b)=fun i => z*reflectedClock A i.rev := by
  funext i
  change mat (rearTableau z A b) (fun _ => (1:K)) i=_
  rw [rearTableau_action z A b (fun _ => (1:K))]
  have e : diag b (fun _ => (1:K))=b := by funext j; rw [diag_apply,mul_one]
  rw [e,actual_adjoint_clock ho ha hn]
  field_simp [hb i.rev]

private theorem rearTableau_seed_raw (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hn : ∀ i,A i i≠0) (hb : ∀ i,b i≠0) (z : K) (i : Fin 8) :
    SDIRKSix.seed (rearTableau z A b) i=z^2/b i.rev*reflectedStageRow A b 1 i.rev := by
  let B := rearTableau z A b
  have e : nodes B=z • (fun j => reflectedClock A j.rev) := rearTableau_clock ho ha hn hb z
  change 2*mat B (nodes B) i-nodes B i*nodes B i=_
  have a : mat B (fun j => reflectedClock A j.rev) i=
      (z/b i.rev)*mat A.transpose (diag b (reflectedClock A)) i.rev :=
    rearTableau_action z A b (reflectedClock A) i
  rw [e,map_smul]
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [a,reflectedStageRow_one_apply]
  field_simp [hb i.rev]

/-- The reflected quadratic coordinate is the actual ordinary seed divided
by its actual terminal value. This is proved by a rank-one genuine paid
row, not by assuming the reverse is an RK method of order seven. -/
theorem rearTableau_seed (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) (hb : ∀ i,b i≠0) (i : Fin 8) :
    SDIRKSix.seed (rearTableau γ⁻¹ A b) i =
      SDIRKSix.seed A i.rev / SDIRKSix.seed A 7 := by
  have t := actual_terminal_seed_nonzero ho ha hd hγ (hb 0)
  have e := congrFun (actual_reflected_weighted_seed ho ha hd hγ) i.rev
  change b i.rev*SDIRKSix.seed A i.rev =
    (SDIRKSix.seed A 7/γ^2)*reflectedStageRow A b 1 i.rev at e
  rw [rearTableau_seed_raw ho ha (fun j => hd j ▸ hγ) hb]
  have hden : γ^2*b i.rev*SDIRKSix.seed A 7≠0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hγ) (hb i.rev)) t
  apply mul_left_cancel₀ hden
  calc
    _ = SDIRKSix.seed A 7*reflectedStageRow A b 1 i.rev := by
      field_simp [hb i.rev,hγ]
    _ = γ^2*(b i.rev*SDIRKSix.seed A i.rev) := by
      rw [e]
      field_simp [hγ]
    _ = _ := by field_simp [t]

/-- Unit-diagonal reflected seed-clock law in every literal coordinate. Its
proof does not divide by any seed except the already-earned terminal one. -/
theorem rearTableau_seed_clock (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) (hb : ∀ i,b i≠0) (i : Fin 8) :
    let B := rearTableau γ⁻¹ A b
    (nodes B i-1)*SDIRKSix.seed B i =
      SDIRKSix.seed B 1*(mat B (SDIRKSix.seed B) i-SDIRKSix.seed B i) := by
  intro B
  let g := SDIRKSix.seed A
  let t := g 7
  let j := i.rev
  let δ := nodes A 7-nodes A 6
  let κ := γ^2+2*γ*δ-δ^2
  let w := weightedSeed A b
  have ht : t≠0 := actual_terminal_seed_nonzero ho ha hd hγ (hb 0)
  have hc : nodes B i=γ⁻¹*reflectedClock A j := congrFun
    (rearTableau_clock ho ha (fun k => hd k ▸ hγ) hb γ⁻¹) i
  have hg : SDIRKSix.seed B i=g j/t := rearTableau_seed ho ha hd hγ hb i
  have hg₁ : SDIRKSix.seed B 1=κ/γ^2 := by
    change SDIRKSix.seed (rearTableau γ⁻¹ A b) 1=_
    rw [rearTableau_seed ho ha hd hγ hb 1,show (1:Fin 8).rev=6 by decide]
    apply (div_eq_div_iff ht (pow_ne_zero 2 hγ)).mpr
    have e := (terminal_seed_formula ho ha hd hγ).2
    change γ^2*g 6=κ*t at e
    linear_combination e
  have hact : mat B (SDIRKSix.seed B) i=(γ⁻¹/b j)*(t⁻¹*mat A.transpose w j) := by
    let f : Fin 8 → K := fun k => t⁻¹*g k
    have e : SDIRKSix.seed B=fun k => f k.rev := by
      funext k
      change SDIRKSix.seed (rearTableau γ⁻¹ A b) k=_
      rw [rearTableau_seed ho ha hd hγ hb k]
      dsimp [f,t,g]
      exact div_eq_inv_mul _ _
    have d : diag b f=t⁻¹ • w := by
      funext k
      change b k*(t⁻¹*g k)=t⁻¹*(b k*g k)
      ring
    change mat (rearTableau γ⁻¹ A b) (SDIRKSix.seed B) i=_
    rw [e,rearTableau_action,d,map_smul,Pi.smul_apply,smul_eq_mul]
  rw [hc,hg,hg₁,hact]
  have e := congrFun (actual_reflected_cubic ho ha hd hγ ht) j
  change γ^2*(reflectedClock A j*(b j*g j)-γ*(b j*g j)) =
    κ*(mat A.transpose w j-γ*(b j*g j)) at e
  apply mul_left_cancel₀
    (show γ^3*b j*t≠0 from mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hγ) (hb j)) ht)
  calc
    _ = γ^2*(reflectedClock A j*(b j*g j)-γ*(b j*g j)) := by
      field_simp [hγ,ht]
    _ = _ := e
    _ = _ := by
      field_simp [hb j,hγ,ht]

private theorem row₂_unit {B : Matrix (Fin 8) (Fin 8) K}
    (hB : B.IsLowerTriangular) (hD : ∀ i,B i i=1) (f : Fin 8 → K) :
    mat B f 2 = B 2 0*f 0+B 2 1*f 1+f 2 := by
  change (∑ j : Fin 8, B 2 j*f j)=_
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
  change B 2 0*f 0+(B 2 1*f 1+(B 2 2*f 2+
    ∑ j : Fin 5, B 2 j.succ.succ.succ*f j.succ.succ.succ))=_
  have z : (∑ j : Fin 5, B 2 j.succ.succ.succ*f j.succ.succ.succ)=0 := by
    apply Finset.sum_eq_zero
    intro j _
    have hj : (2:Fin 8)<j.succ.succ.succ := by change 2<j.val+1+1+1; omega
    rw [@hB (2:Fin 8) j.succ.succ.succ hj,zero_mul]
  rw [hD,z,add_zero,one_mul]
  ring

/-- The scalar read takes only the actual unit-diagonal first three clocks
and the cubic law at coordinate two. No ordinary order or nonzero near-edge
tap is built into this finite-row calculation. -/
theorem arithmeticRead_from_unit_cubic {B : Matrix (Fin 8) (Fin 8) K} {v : K}
    (hB : B.IsLowerTriangular) (hD : ∀ i,B i i=1) (hv : v≠0)
    (c₁ : nodes B 1=1+v) (c₂ : nodes B 2=1+2*v)
    (law : (nodes B 2-1)*SDIRKSix.seed B 2 =
      SDIRKSix.seed B 1*(mat B (SDIRKSix.seed B) 2-SDIRKSix.seed B 2)) :
    ArithmeticRead v (B 2 1) (fun i => SDIRKSix.seed B (frontStage i)) := by
  let r := B 2 1
  have c₀ : nodes B 0=1 := clock₀ hB hD
  have t₁ : B 1 0=v := by
    have e := clock₁ hB hD
    linear_combination c₁-e
  have hsum : B 2 0+r=2*v := by
    have e := row₂_unit hB hD (1:Fin 8 → K)
    change nodes B 2=B 2 0*(1:K)+r*(1:K)+1 at e
    linear_combination c₂-e
  have b20 : B 2 0=2*v-r := eq_sub_of_add_eq hsum
  have g₀ : SDIRKSix.seed B 0=1 := by rw [seed₀ hB hD,one_pow]
  have g₁ : SDIRKSix.seed B 1=arithmeticKappa v := by
    rw [seed₁ hB hD,t₁]
    unfold arithmeticKappa
    ring
  have g₂ : SDIRKSix.seed B 2=arithmeticKappa (2*v)+2*v*r := by
    change 2*mat B (nodes B) 2-nodes B 2*nodes B 2=_
    rw [row₂_unit hB hD,c₀,c₁,c₂,b20]
    unfold arithmeticKappa
    change 2*((2*v-r)*1+r*(1+v)+(1+2*v))-(1+2*v)*(1+2*v)=_
    ring
  have advance : mat B (SDIRKSix.seed B) 2-SDIRKSix.seed B 2=
      2*v+r*(arithmeticKappa v-1) := by
    rw [row₂_unit hB hD,g₀,g₁,b20]
    change (2*v-r)*1+r*arithmeticKappa v+SDIRKSix.seed B 2-SDIRKSix.seed B 2=_
    ring
  rw [advance,c₂,g₂,g₁] at law
  have tap : arithmeticD v*r=2*v*(3*v-2) := by
    have e : v*(arithmeticD v*r-2*v*(3*v-2))=0 := by
      unfold arithmeticD arithmeticKappa at *
      linear_combination law
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hv)
  exact ⟨tap,g₀,g₁,g₂⟩

theorem actual_endScale_nonzero (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) (b0 : b 0≠0) :
    endScale γ⁻¹ A≠0 := by
  change seed γ⁻¹ A 7≠0
  rw [seed_scale]
  change (γ⁻¹)^2*SDIRKSix.seed A 7≠0
  exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hγ))
    (actual_terminal_seed_nonzero ho ha hd hγ b0)

theorem actual_front_spacing_nonzero (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) {u : K}
    (hF : ∀ i : Fin 3, clock γ⁻¹ A (frontStage i)=localClock u i) : u≠0 := by
  have e := hF 1
  change clock γ⁻¹ A 1=1+((1:Fin 3).val:K)*u at e
  rw [show ((1:Fin 3).val:K)=1 by norm_num,one_mul,
    clock_scale,Pi.smul_apply,smul_eq_mul,clock₁ ha hd,mul_add,inv_mul_cancel₀ hγ] at e
  have q : γ⁻¹*A 1 0=u := by linear_combination e
  rw [←q]
  exact mul_ne_zero (inv_ne_zero hγ) (first_tap_ne_zero ho ha hd hγ)

theorem actual_rear_spacing_nonzero (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) {v : K}
    (hR : ∀ i : Fin 3, clock γ⁻¹ A (rearStage i)=γ⁻¹-1-(i.val:K)*v) : v≠0 := by
  intro h
  have e := hR 1
  have t := hR 0
  rw [h,mul_zero,sub_zero] at e t
  change clock γ⁻¹ A 6=_ at e
  change clock γ⁻¹ A 7=_ at t
  have q := t.trans e.symm
  rw [clock_scale,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul] at q
  exact (terminal_chronology ho ha hd hγ).2.2.2.1 (mul_left_cancel₀ (inv_ne_zero hγ) q)

/-- Once the literal terminal three clocks have the arithmetic spacing,
the exact reflected arithmetic read is forced by the original HasOrder.
There is no rear tap-law, proportionality, or seed-live hypothesis. -/
theorem actual_rear_arithmetic_read (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) (hb : ∀ i,b i≠0) {v : K}
    (hR : ∀ i : Fin 3, clock γ⁻¹ A (rearStage i)=γ⁻¹-1-(i.val:K)*v) :
    ArithmeticRead v (rearTableau γ⁻¹ A b 2 1)
      (fun i => (endScale γ⁻¹ A)⁻¹ * seed γ⁻¹ A (rearStage i)) := by
  let B := rearTableau γ⁻¹ A b
  have hn (i : Fin 8) : A i i≠0 := hd i ▸ hγ
  have g7 := actual_terminal_seed_nonzero ho ha hd hγ (hb 0)
  have nc (i : Fin 3) : nodes B (frontStage i)=localClock v i := by
    have e := hR i
    rw [show clock γ⁻¹ A (rearStage i)=γ⁻¹*nodes A (rearStage i) by rw [clock_scale]; rfl] at e
    change nodes (rearTableau γ⁻¹ A b) (frontStage i)=1+(i.val:K)*v
    rw [rearTableau_clock ho ha hn hb]
    change γ⁻¹*(1-nodes A (rearStage i))=_
    linear_combination -e
  have c₁ : nodes B 1=1+v := by
    have e := nc 1
    change nodes B 1=1+((1:Fin 3).val:K)*v at e
    rwa [show ((1:Fin 3).val:K)=1 by norm_num,one_mul] at e
  have c₂ : nodes B 2=1+2*v := by
    have e := nc 2
    change nodes B 2=1+((2:Fin 3).val:K)*v at e
    rwa [show ((2:Fin 3).val:K)=2 by norm_num] at e
  have hv : v≠0 := actual_rear_spacing_nonzero ho ha hd hγ hR
  have ar := arithmeticRead_from_unit_cubic (rearTableau_lower (b:=b) ha γ⁻¹)
    (rearTableau_diagonal hd hγ hb) hv c₁ c₂ (rearTableau_seed_clock ho ha hd hγ hb 2)
  have equiv : (fun i : Fin 3 => SDIRKSix.seed B (frontStage i)) =
      fun i => (endScale γ⁻¹ A)⁻¹*seed γ⁻¹ A (rearStage i) := by
    funext i
    change SDIRKSix.seed (rearTableau γ⁻¹ A b) (frontStage i)=_
    rw [rearTableau_seed ho ha hd hγ hb]
    change SDIRKSix.seed A (rearStage i)/SDIRKSix.seed A 7 =
      (seed γ⁻¹ A 7)⁻¹ * seed γ⁻¹ A (rearStage i)
    rw [seed_scale]
    change SDIRKSix.seed A (rearStage i)/SDIRKSix.seed A 7 =
      ((γ⁻¹)^2*SDIRKSix.seed A 7)⁻¹*((γ⁻¹)^2*SDIRKSix.seed A (rearStage i))
    field_simp [g7,hγ]
  rw [equiv] at ar
  exact ar

/-- Both literal profiles are now earned from the original tableau once
its two arithmetic chronologies are known. In particular the profile
statement does not require the four interior seed guards. -/
theorem actual_arithmetic_face
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (hb : ∀ i,b i≠0) {u v : K}
    (hF : ∀ i : Fin 3, clock γ⁻¹ A (frontStage i)=localClock u i)
    (hR : ∀ i : Fin 3, clock γ⁻¹ A (rearStage i)=γ⁻¹-1-(i.val:K)*v) :
    ArithmeticFace γ⁻¹ u v ((γ⁻¹ • A) 2 1) (rearTableau γ⁻¹ A b 2 1) A := by
  have hu := actual_front_spacing_nonzero ho ha hd hγ hF
  have hv := actual_rear_spacing_nonzero ho ha hd hγ hR
  exact ⟨hu,hv,hF,hR,actual_front_arithmetic_read ho ha hd hγ hu hF,
    actual_rear_arithmetic_read ho ha hd hγ hb hR⟩

variable [CharZero K]

/-- The arithmetic certificate's exact scalar projection from the original
tableau, given the two literal arithmetic chronologies and four interior
seed guards. The endpoint seed guards and the rear scalar read are derived. -/
theorem actual_certificate_projection_of_arithmetic
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (hb : ∀ i,b i≠0) {u v : K}
    (hF : ∀ i : Fin 3, clock γ⁻¹ A (frontStage i)=localClock u i)
    (hR : ∀ i : Fin 3, clock γ⁻¹ A (rearStage i)=γ⁻¹-1-(i.val:K)*v)
    (f1 : seed γ⁻¹ A 1≠0) (f2 : seed γ⁻¹ A 2≠0)
    (r6 : seed γ⁻¹ A 6≠0) (r5 : seed γ⁻¹ A 5≠0) :
    certificateD 0 γ⁻¹ u v*certificateD 1 γ⁻¹ v u+
      certificateD 1 γ⁻¹ u v*certificateD 0 γ⁻¹ v u=0 := by
  have f0 : seed γ⁻¹ A 0≠0 := by
    rw [seed_scale]
    change (γ⁻¹)^2*SDIRKSix.seed A 0≠0
    rw [seed₀ ha hd]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hγ)) (pow_ne_zero 2 hγ)
  have r7 : seed γ⁻¹ A 7≠0 := actual_endScale_nonzero ho ha hd hγ (hb 0)
  have gf (i : Fin 3) : seed γ⁻¹ A (frontStage i)≠0 := by
    fin_cases i
    exacts [f0,f1,f2]
  have gr (i : Fin 3) : seed γ⁻¹ A (rearStage i)≠0 := by
    fin_cases i
    exacts [r7,r6,r5]
  have face := actual_arithmetic_face ho ha hd hγ hb hF hR
  exact actual_certificate_projection_zero ho ha (fun i => hd i ▸ hγ) hb
    (literalBanks_of_arithmetic u v face.u_ne face.v_ne hF hR gf gr) face

#print axioms actual_adjoint_clock
#print axioms rearTableau_seed
#print axioms rearTableau_seed_clock
#print axioms actual_rear_arithmetic_read
#print axioms actual_arithmetic_face
#print axioms actual_certificate_projection_of_arithmetic

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
