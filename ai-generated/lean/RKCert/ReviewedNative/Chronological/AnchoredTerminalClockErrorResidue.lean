module

public import RKCert.ReviewedNative.Chronological.AnchoredTerminalClockFirstJet
public import RKCert.ReviewedNative.Chronological.RationalLinearClockErrorResidue
import RKCert.ReviewedNative.Chronological.ProperClockEigenPairing
import RKCert.ReviewedNative.Chronological.RationalRegularResidueRead
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

public section

/-! # The actual terminal clock error detects every leading eigendirection -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Reverse

set_option maxHeartbeats 800000

variable {K : Type*} [Field K]

private theorem clock_commuting_entry {J : Type*} [Fintype J]
    (B : Matrix J J K) (x : J → K)
    (comm : ∀ v, B.mulVecLin (x*v)=x*B.mulVecLin v)
    (i j : J) (off : x j≠x i) : B i j=0 := by
  classical
  have eq := congrFun (comm (Pi.single j 1)) i
  change (∑ k, B i k*(x k*((Pi.single j (1:K) : J → K) k)))=
    x i*∑ k, B i k*((Pi.single j (1:K) : J → K) k) at eq
  have lhs : (∑ k, B i k*(x k*((Pi.single j (1:K) : J → K) k)))=B i j*x j := by
    rw [Finset.sum_eq_single j]
    · rw [Pi.single_eq_same,mul_one]
    · intro k _ hk
      rw [Pi.single_eq_of_ne hk, mul_zero,mul_zero]
    · simp
  rw [lhs] at eq
  have rhs : (∑ k, B i k*((Pi.single j (1:K) : J → K) k))=B i j := by
    change B i ⬝ᵥ (Pi.single j (1:K) : J → K)=B i j
    exact dotProduct_single_one _ _
  rw [rhs] at eq
  have zero : B i j*(x j-x i)=0 := by
    rw [mul_sub,eq,mul_comm (B i j) (x i),sub_self]
  exact (mul_eq_zero.mp zero).resolve_right (sub_ne_zero.mpr off)

private theorem residue_smul {f : RatFunc K} (hf : f.intDegree≤0) (a : K) :
    infinityResidue (a • f)=a*infinityResidue f := by
  rw [RatFunc.smul_eq_C_mul,infinityResidue_mul (RatFunc.intDegree_C _).le hf,infinityResidue_const]

/-- A literal clock-commuting terminal block lets the first jet detect
the constant clock error on each nonzero right eigendirection. -/
private theorem physicalPrefix_terminal_clock_error_detects_eigen
    {n b c : ℕ} {β : Type*} [Fintype β]
    (M : Matrix (Fin n) (Fin n) K) (clk : Fin n → K) (bc : b≤c)
    (comm :
      let J := PhysicalInterval n b c
      let B : Matrix J J K := M.submatrix Subtype.val Subtype.val
      let y := fun i : J => clk i.val
      ∀ v, B.mulVecLin (y*v)=y*B.mulVecLin v)
    (U : Matrix (PhysicalPrefix n c) β (RatFunc K)) (G : Matrix β β (RatFunc K)) :
    let I := PhysicalPrefix n c
    let x := fun i : I => clk i.val
    (∀ i : PhysicalPrefix n b, ∀ j, (U (physicalPrefixInclusion bc i) j).intDegree≤0) →
    (∀ i j, (G i j).intDegree≤0) →
    (∀ i, rationalRowShift G (U i)-x i • U i∈regularRationalRows K β) →
    (∀ i, (RatFunc.X : RatFunc K)⁻¹ • (x i • U i)-
      ∑ k, M i.val k.val • U k∈regularRationalRows K β) →
    (∀ i, x i≠0 → ∀ j, (U i j).intDegree≤2) →
    let V₂ := properQuadraticLeading x U
    let G₀ := regularTransferLeading G
    let G₁ := regularTransferFirstJet G
    Function.Injective V₂.mulVecLin →
    (∀ i j, (V₂*G₀) i j=x i.val*V₂ i j) →
    (∀ (ξ : K) (z : β → K), G₀ *ᵥ z=ξ • z →
      ∀ i, x i.val=ξ → (V₂ *ᵥ (G₁ *ᵥ z)) i=-(2*ξ)*(V₂ *ᵥ z) i) →
    ∀ (ξ : K) (z : β → K), z≠0 → G₀ *ᵥ z=ξ • z →
      ∃ i : I, b ≤ i.val.val ∧ x i=ξ ∧
        (fun j => infinityResidue ((rationalRowShift G (U i)-x i • U i) j)) ⬝ᵥ z≠0 := by
  classical
  intro I x regHead regG shift prim cap V₂ G₀ G₁ inj law matching ξ z nz eig
  let s : RatFunc K := (RatFunc.X : RatFunc K)⁻¹
  let W := regularRationalRows K β
  have ds : s.intDegree=-1 := by
    change ((RatFunc.X : RatFunc K)⁻¹).intDegree=-1
    rw [RatFunc.intDegree_inv,RatFunc.intDegree_X]
  have small : rationalGrowthBelow s 0 := Or.inr (by rw [ds]; decide)
  obtain ⟨i,iz⟩ : ∃ i : {i : I // x i≠0}, (V₂ *ᵥ z) i≠0 := by
    by_contra! all
    exact nz (inj ((funext all).trans (map_zero V₂.mulVecLin).symm))
  have clock : x i.val=ξ := by
    have q : (V₂ *ᵥ (G₀ *ᵥ z)) i=x i.val*(V₂ *ᵥ z) i := by
      rw [Matrix.mulVec_mulVec]
      change (∑ j, (V₂*G₀) i j*z j)=_
      rw [show x i.val*(V₂ *ᵥ z) i=∑ j, x i.val*(V₂ i j*z j) from Finset.mul_sum ..]
      exact Finset.sum_congr rfl (fun j _ => by rw [law,mul_assoc])
    rw [eig,Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul] at q
    exact (mul_right_cancel₀ iz q).symm
  have ξ0 : ξ≠0 := clock ▸ i.property
  have block : b ≤ i.val.val.val := by
    by_contra! hb
    let k : PhysicalPrefix n b := ⟨i.val.val,i.val.property.1,hb⟩
    have hz (j : β) : V₂ i j=0 := by
      change properQuadraticLeading x U i j=0
      rw [properQuadraticLeading_apply]
      apply infinityResidue_eq_zero_of_below
      have q : (U i.val j).intDegree≤0 := regHead k j
      have sm : rationalGrowthBelow (quadraticGrowthScale K) 0 :=
        Or.inr (by rw [quadraticGrowthScale_intDegree]; decide)
      simpa only [add_zero] using sm.mul q
    exact iz (by simp only [Matrix.mulVec,dotProduct,hz,zero_mul,Finset.sum_const_zero])
  let J := PhysicalInterval n b c
  let B : Matrix J J K := M.submatrix Subtype.val Subtype.val
  change ∀ v, B.mulVecLin ((fun p : J => clk p.val)*v)=
    (fun p : J => clk p.val)*B.mulVecLin v at comm
  let a : I → K := fun k => if b≤k.val.val then M i.val.val k.val else 0
  have vanish (k : I) (off : x k≠ξ) : a k=0 := by
    by_cases hk : b≤k.val.val
    · change (if b≤k.val.val then M i.val.val k.val else 0)=0
      rw [ite_eq_left hk]
      exact clock_commuting_entry B _ comm ⟨i.val.val,block,i.val.property.2⟩
        ⟨k.val,hk,k.property.2⟩ (by change x k ≠ x i.val; rw [clock]; exact off)
    · exact ite_eq_right hk
  let F : β → RatFunc K := ∑ k : I, a k • U k
  let Head : β → RatFunc K := ∑ k : I, (M i.val.val k.val-a k) • U k
  have head : Head∈W := by
    apply W.sum_mem
    intro k _
    by_cases hk : b≤k.val.val
    · change (M i.val.val k.val-
        (if b≤k.val.val then M i.val.val k.val else 0)) • U k∈W
      rw [ite_eq_left hk,sub_self,zero_smul]
      exact W.zero_mem
    · let l : PhysicalPrefix n b := ⟨k.val,k.property.1,Nat.lt_of_not_ge hk⟩
      exact W.smul_mem _ ((mem_regularRationalRows _).mpr (regHead l))
  have add : Head+F=∑ k : I, M i.val.val k.val • U k := by
    change (∑ k : I, (M i.val.val k.val-a k) • U k)+
      (∑ k : I, a k • U k)=_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun k _ => by rw [← add_smul,sub_add_cancel])
  have primF : s • (ξ • U i.val)-F∈W := by
    have eq : s • (ξ • U i.val)-F=
        (s • (x i.val • U i.val)-∑ k : I, M i.val.val k.val • U k)+Head := by
      rw [← add,clock]
      abel
    rw [eq]
    exact W.add_mem (prim i.val) head
  let R := s • (ξ • U i.val)-F
  have eqF (j : β) : F j=s*(RatFunc.C ξ*U i.val j)-R j := by
    change F j=s*(RatFunc.C ξ*U i.val j)-(s • (ξ • U i.val)-F) j
    rw [Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,RatFunc.smul_eq_C_mul,smul_eq_mul]
    exact (sub_sub_cancel _ _).symm
  have degR (j : β) : (R j).intDegree≤0 := (mem_regularRationalRows _).mp primF j
  have capF (j : β) : (F j).intDegree≤1 := by
    rw [eqF,sub_eq_add_neg]
    refine rational_intDegree_add_le_of_nonneg (by decide : 0≤(1:ℤ))
      (rational_intDegree_mul_le_of_nonneg (by decide : 0≤(-1:ℤ)+2) ds.le
        (rational_intDegree_mul_le_of_nonneg (by decide : 0≤(0:ℤ)+2)
          (RatFunc.intDegree_C _).le (cap i.val i.property j))) ?_
    rw [RatFunc.intDegree_neg]
    exact (degR j).trans (by decide)
  have Flead (j : β) : infinityResidue (s*F j)=ξ*V₂ i j := by
    have scale : (quadraticGrowthScale K*U i.val j).intDegree≤0 :=
      rational_intDegree_mul_le_of_nonneg (by decide : 0≤(-2:ℤ)+2)
        quadraticGrowthScale_intDegree.le (cap i.val i.property j)
    change infinityResidue (s*F j)=ξ*properQuadraticLeading x U i j
    rw [properQuadraticLeading_apply,← infinityResidue_const ξ,
      ← infinityResidue_mul (RatFunc.intDegree_C _).le scale]
    refine infinityResidue_eq_of_below_sub
      (rational_intDegree_mul_le_of_nonneg (by decide : 0≤(-1:ℤ)+1) ds.le (capF j))
      (rational_intDegree_mul_le_of_nonneg le_rfl (RatFunc.intDegree_C _).le scale) ?_
    have eq : s*F j-RatFunc.C ξ*(quadraticGrowthScale K*U i.val j)=-(s*R j) := by
      rw [eqF,quadraticGrowthScale_eq]
      change s*(s*(RatFunc.C ξ*U i.val j)-R j)-RatFunc.C ξ*((s*s)*U i.val j)=-(s*R j)
      ring
    rw [eq]
    exact (by simpa only [add_zero] using (small.mul (degR j)).neg)
  let E (k : I) := rationalRowShift G (U k)-x k • U k
  have equiv : rationalRowShift G F-ξ • F=∑ k : I, a k • E k := by
    change rationalRowShift G (∑ k : I, a k • U k)-ξ • (∑ k : I, a k • U k)=_
    rw [map_sum,Finset.smul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [map_smul]
    by_cases h : x k=ξ
    · rw [show E k=rationalRowShift G (U k)-x k • U k from rfl,h,smul_sub,
        smul_comm ξ (a k)]
    · simp only [vanish k h,zero_smul,smul_zero,sub_zero]
  have regE : rationalRowShift G F-ξ • F∈W := by
    rw [equiv]
    exact W.sum_mem (fun k _ => W.smul_mem _ (shift k))
  have A := rational_clock_linear_error_residue G regG F ξ capF
    (fun j => by simpa only [Pi.sub_apply,Pi.smul_apply,RatFunc.smul_eq_C_mul]
      using (mem_regularRationalRows _).mp regE j)
  let l : β → K := fun j => infinityResidue (s*F j)
  let v : β → K := fun j => infinityFirstJet (s*F j)
  let u : β → K := fun j => infinityResidue ((rationalRowShift G F-ξ • F) j)
  have eqU : u=(v+l) ᵥ* G₀+l ᵥ* G₁-ξ • v := by
    funext j
    change infinityResidue ((rationalRowShift G F-ξ • F) j)=((v+l) ᵥ* G₀+l ᵥ* G₁-ξ • v) j
    rw [Pi.sub_apply,Pi.smul_apply,RatFunc.smul_eq_C_mul]
    exact A j
  have scalarLead : l=ξ • V₂ i := funext Flead
  have paired : u ⬝ᵥ z= -(ξ*ξ)*(V₂ *ᵥ z) i := by
    rw [eqU,sub_dotProduct,add_dotProduct,← Matrix.dotProduct_mulVec,← Matrix.dotProduct_mulVec]
    rw [eig,dotProduct_smul,add_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,scalarLead,
      smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]
    change ξ*(v ⬝ᵥ z+ξ*(V₂ *ᵥ z) i)+ξ*(V₂ *ᵥ (G₁ *ᵥ z)) i-ξ*(v ⬝ᵥ z)=_
    rw [matching ξ z eig i clock]
    ring
  by_contra! no
  have uj (j : β) : u j=∑ k : I, a k*infinityResidue (E k j) := by
    change infinityResidue ((rationalRowShift G F-ξ • F) j)=_
    rw [equiv,Finset.sum_apply,(infinityResidue_sum Finset.univ
      (fun k : I => (a k • E k) j)
      (fun k _ => (mem_regularRationalRows _).mp (W.smul_mem _ (shift k)) j)).2]
    exact Finset.sum_congr rfl (fun k _ => residue_smul ((mem_regularRationalRows _).mp (shift k) j) (a k))
  have ueq : u=∑ k : I, a k • (fun j => infinityResidue (E k j)) := by
    funext j
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using uj j
  have done : u ⬝ᵥ z=0 := by
    rw [ueq,sum_dotProduct]
    refine Finset.sum_eq_zero (fun k _ => ?_)
    rw [smul_dotProduct,smul_eq_mul]
    by_cases bk : b≤k.val.val
    · by_cases xk : x k=ξ
      · rw [show (fun j => infinityResidue (E k j)) ⬝ᵥ z=0 from no k bk xk,mul_zero]
      · rw [vanish k xk,zero_mul]
    · rw [show a k=0 from ite_eq_right bk,zero_mul]
  exact (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero ξ0 ξ0)) iz) (paired.symm.trans done)

/-- On an actual full terminal block, the regular clock error has a
nonzero constant residue on every nonzero right eigenvector of the
same normalized transfer. A detecting row is on that eigenvector's
own clock and inside the terminal block. This reads only the first
jet, with no extra integer-unit or characteristic assumption. -/
theorem ResidualBand.first_deficient_terminal_clock_error_detects_eigen_of_two
    {β : Type*} [Fintype β] {d g : ℕ} (P : ResidualBand K d g)
    (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 2≤g) (near : 2*g*g+5*g≤d+1) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T₀ (C₀ ⊓ annih P.W)
    let b := g*g+3*g
    let c := g*g+5*g
    let bc : b≤c := by dsimp only [b,c]; omega
    let I := PhysicalPrefix (d+1) c
    let x := fun i : I => P.x i.val
    rowIngress T₀ 0 (e (g-1)+1) (e g)<g →
    ∀ (U : Matrix I β (RatFunc K)) (G : Matrix β β (RatFunc K)),
    (∀ i : PhysicalPrefix (d+1) b, ∀ j, (U (physicalPrefixInclusion bc i) j).intDegree≤0) →
    (∀ i j, (G i j).intDegree≤0) →
    (∀ i, rationalRowShift G (U i)-x i • U i∈regularRationalRows K β) →
    (∀ i, (RatFunc.X : RatFunc K)⁻¹ • (x i • U i)-
      ∑ k, P.primitiveMatrix i.val k.val • U k∈regularRationalRows K β) →
    (∀ i, x i≠0 → ∀ j, (U i j).intDegree≤2) →
    let V₂ := properQuadraticLeading x U
    let G₀ := regularTransferLeading G
    let G₁ := regularTransferFirstJet G
    Function.Injective V₂.mulVecLin →
    (∀ i j, (V₂*G₀) i j=x i.val*V₂ i j) →
    (∀ (ξ : K) (z : β → K), G₀ *ᵥ z=ξ • z →
      ∀ i, x i.val=ξ → (V₂ *ᵥ (G₁ *ᵥ z)) i=-(2*ξ)*(V₂ *ᵥ z) i) →
    ∀ (ξ : K) (z : β → K), z≠0 → G₀ *ᵥ z=ξ • z →
      ∃ i : I, b ≤ i.val.val ∧ x i=ξ ∧
        (fun j => infinityResidue ((rationalRowShift G (U i)-x i • U i) j)) ⬝ᵥ z≠0 := by
  intro T₀ C₀ e b c bc I x short U G
  obtain ⟨_,_,comm⟩ := P.first_deficient_columns tri origin top large near short
  exact physicalPrefix_terminal_clock_error_detects_eigen P.primitiveMatrix P.x bc comm U G

theorem ResidualBand.first_deficient_terminal_clock_error_detects_eigen
    {β : Type*} [Fintype β] {d g : ℕ} (P : ResidualBand K d g)
    (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (near : 2*g*g+5*g≤d+1) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T₀ (C₀ ⊓ annih P.W)
    let b := g*g+3*g
    let c := g*g+5*g
    let bc : b≤c := by dsimp only [b,c]; omega
    let I := PhysicalPrefix (d+1) c
    let x := fun i : I => P.x i.val
    rowIngress T₀ 0 (e (g-1)+1) (e g)<g →
    ∀ (U : Matrix I β (RatFunc K)) (G : Matrix β β (RatFunc K)),
    (∀ i : PhysicalPrefix (d+1) b, ∀ j, (U (physicalPrefixInclusion bc i) j).intDegree≤0) →
    (∀ i j, (G i j).intDegree≤0) →
    (∀ i, rationalRowShift G (U i)-x i • U i∈regularRationalRows K β) →
    (∀ i, (RatFunc.X : RatFunc K)⁻¹ • (x i • U i)-
      ∑ k, P.primitiveMatrix i.val k.val • U k∈regularRationalRows K β) →
    (∀ i, x i≠0 → ∀ j, (U i j).intDegree≤2) →
    let V₂ := properQuadraticLeading x U
    let G₀ := regularTransferLeading G
    let G₁ := regularTransferFirstJet G
    Function.Injective V₂.mulVecLin →
    (∀ i j, (V₂*G₀) i j=x i.val*V₂ i j) →
    (∀ (ξ : K) (z : β → K), G₀ *ᵥ z=ξ • z →
      ∀ i, x i.val=ξ → (V₂ *ᵥ (G₁ *ᵥ z)) i=-(2*ξ)*(V₂ *ᵥ z) i) →
    ∀ (ξ : K) (z : β → K), z≠0 → G₀ *ᵥ z=ξ • z →
      ∃ i : I, b ≤ i.val.val ∧ x i=ξ ∧
        (fun j => infinityResidue ((rationalRowShift G (U i)-x i • U i) j)) ⬝ᵥ z≠0 := by
  exact P.first_deficient_terminal_clock_error_detects_eigen_of_two origin top tri (by omega : 2≤g) near

private theorem exists_clock_eigenvector {I β : Type*} [Fintype I] [Fintype β] [Nonempty β]
    (x : I → K) (V : Matrix I β K) (G : Matrix β β K)
    (inj : Function.Injective V.mulVecLin)
    (law : ∀ i j, (V*G) i j=x i*V i j) :
    ∃ (ξ : K) (z : β → K), z≠0 ∧ G *ᵥ z=ξ • z := by
  classical
  let j := Classical.choice (inferInstance : Nonempty β)
  let u := (Pi.single j (1:K) : β → K)
  have u0 : u≠0 := by
    intro zero
    have q := congrFun zero j
    change (Pi.single j (1:K) : β → K) j=0 at q
    rw [Pi.single_eq_same] at q
    exact one_ne_zero q
  obtain ⟨i,hi⟩ : ∃ i, (V *ᵥ u) i≠0 := by
    by_contra! all
    exact u0 (inj ((funext all).trans (map_zero V.mulVecLin).symm))
  have row0 : V i≠0 := by
    intro h
    exact hi (by change V i ⬝ᵥ u=0; rw [h,zero_dotProduct])
  have left : V i ᵥ* G=x i • V i := funext (law i)
  obtain ⟨z,ze,zn⟩ := (proper_clock_left_eigen_pairing x V G inj law (x i) (V i) left).2 row0
  exact ⟨x i,z,fun q => zn (by rw [q,map_zero]),ze⟩

/-- The nonzero ground-field clock error on a leading right
eigendirection follows from regularity and the literal terminal block,
with no constraint on the number of other stages. -/
theorem physicalPrefix_terminal_clock_error_witness
    {n b c : ℕ} {κ β : Type*} [Fintype κ] [DecidableEq κ] [Fintype β] [Nonempty β]
    (M : Matrix (Fin n) (Fin n) K) (clk : Fin n → K) (W : Submodule K (Fin n → K))
    (bc : b≤c)
    (comm :
      let J := PhysicalInterval n b c
      let B : Matrix J J K := M.submatrix Subtype.val Subtype.val
      let y := fun i : J => clk i.val
      ∀ v, B.mulVecLin (y*v)=y*B.mulVecLin v)
    (L : ((PhysicalPrefix n c → K) ⧸ prefixErrors W c) ≃ₗ[K] (κ → K))
    (U : Matrix (PhysicalPrefix n c) β (RatFunc K)) (G : Matrix β β (RatFunc K)) :
    let I := PhysicalPrefix n c
    let x := fun i : I => clk i.val
    let Q := (L.toLinearMap.comp (prefixErrors W c).mkQ).toMatrix'
    let T := (L.toLinearMap.comp (prefixClock clk W c)).toMatrix'
    (∀ i : PhysicalPrefix n b, ∀ j, (U (physicalPrefixInclusion bc i) j).intDegree≤0) →
    (∀ i j, (G i j).intDegree≤0) →
    Q.map (algebraMap K (RatFunc K)) * U.map (parameterShift (1:K))*G=
      T.map (algebraMap K (RatFunc K))*U →
    (∀ i, rationalRowShift G (U i)-x i • U i∈regularRationalRows K β) →
    (∀ i, (RatFunc.X : RatFunc K)⁻¹ • (x i • U i)-
      ∑ k, M i.val k.val • U k∈regularRationalRows K β) →
    (∀ i, x i≠0 → ∀ j, (U i j).intDegree≤2) →
    let V₂ := properQuadraticLeading x U
    let G₀ := regularTransferLeading G
    let G₁ := regularTransferFirstJet G
    Function.Injective V₂.mulVecLin →
    (∀ i j, (V₂*G₀) i j=x i.val*V₂ i j) →
    (∀ (ξ : K) (z : β → K), G₀ *ᵥ z=ξ • z →
      ∀ i, x i.val=ξ → (V₂ *ᵥ (G₁ *ᵥ z)) i=-(2*ξ)*(V₂ *ᵥ z) i) →
    ∃ (ξ : K) (z : β → K), z≠0 ∧ G₀ *ᵥ z=ξ • z ∧
      let eC : I → K := fun i =>
        (fun j => infinityResidue ((rationalRowShift G (U i)-x i • U i) j)) ⬝ᵥ z
      eC∈prefixErrors W c ∧ eC≠0 := by
  classical
  intro I x Q T regHead regG tr shift prim cap V₂ G₀ G₁ inj law matching
  obtain ⟨ξ,z,zn,eig⟩ := exists_clock_eigenvector (fun i : {i : I // x i≠0} => x i.val) V₂ G₀ inj law
  let E : I → β → K := fun i j => infinityResidue ((rationalRowShift G (U i)-x i • U i) j)
  let eC : I → K := fun i => E i ⬝ᵥ z
  have notZero : eC≠0 := by
    obtain ⟨i,_,_,seen⟩ :=
      physicalPrefix_terminal_clock_error_detects_eigen M clk bc comm U G regHead regG
        shift prim cap inj law matching ξ z zn eig
    exact fun q => seen (congrFun q i)
  have qClk := (physicalPrefix_reads_as_products M clk W L).2
  change Q*diagonal x=T at qClk
  have readError (j : β) :
      rationalRead Q (fun i => (rationalRowShift G (U i)-x i • U i) j)=0 := by
    have right : (fun i => (x i • U i) j)=rationalRead (diagonal x) (fun i => U i j) :=
      funext fun i => (rationalRead_diagonal_apply x (fun i => U i j) i).symm
    change rationalRead Q ((fun i => rationalRowShift G (U i) j)-(fun i => (x i • U i) j))=0
    rw [map_sub,right,← LinearMap.comp_apply,← rationalRead_mul,qClk]
    apply sub_eq_zero.mpr
    funext i
    change (Q.map (algebraMap K (RatFunc K))*(U.map (parameterShift (1:K))*G)) i j=
      (T.map (algebraMap K (RatFunc K))*U) i j
    rw [← Matrix.mul_assoc,tr]
  have errCol (j : β) : (fun i => E i j)∈prefixErrors W c := by
    let v : I → RatFunc K := fun i => (rationalRowShift G (U i)-x i • U i) j
    have rv (i : I) : (v i).intDegree≤0 := (mem_regularRationalRows _).mp (shift i) j
    apply (Submodule.Quotient.mk_eq_zero _).mp
    apply L.injective
    rw [map_zero]
    change (L.toLinearMap.comp (prefixErrors W c).mkQ) (infinityResidue ∘ v)=0
    rw [← LinearMap.toMatrix'_mulVec]
    change Q.mulVecLin (infinityResidue ∘ v)=0
    funext i
    rw [← (rationalRead_regular_residue Q v rv i).2,readError j,Pi.zero_apply,
      infinityResidue_eq_zero_of_below (Or.inl rfl : rationalGrowthBelow (0 : RatFunc K) 0)]
    rfl
  have err : eC∈prefixErrors W c := by
    have eq : eC=∑ j : β, z j • (fun i => E i j) := by
      funext i
      change (∑ j, E i j*z j)=(∑ j : β, z j • (fun k => E k j)) i
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
    rw [eq]
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (errCol j))
  exact ⟨ξ,z,zn,eig,err,notZero⟩

/-- The nonzero terminal constant clock error occurs in the actual
ground-field error space, on a right eigendirection of the same
normalized transfer. This is the common witness used for full
visibility at either an early or the first fully visible cut. -/
theorem ResidualBand.first_deficient_terminal_clock_error_witness_of_two
    {κ β : Type*} [Fintype κ] [DecidableEq κ] [Fintype β] [Nonempty β]
    {d g : ℕ} (P : ResidualBand K d g)
    (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 2≤g) (near : 2*g*g+5*g≤d+1) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T₀ (C₀ ⊓ annih P.W)
    let h := g*g+3*g
    let c := g*g+5*g
    let hc : h≤c := by dsimp only [h,c]; omega
    let I := PhysicalPrefix (d+1) c
    let x := fun i : I => P.x i.val
    rowIngress T₀ 0 (e (g-1)+1) (e g)<g →
    ∀ (L : ((I → K) ⧸ prefixErrors P.W c) ≃ₗ[K] (κ → K))
      (U : Matrix I β (RatFunc K)) (G : Matrix β β (RatFunc K)),
    let Q := (L.toLinearMap.comp (prefixErrors P.W c).mkQ).toMatrix'
    let T := (L.toLinearMap.comp (prefixClock P.x P.W c)).toMatrix'
    (∀ i : PhysicalPrefix (d+1) h, ∀ j, (U (physicalPrefixInclusion hc i) j).intDegree≤0) →
    (∀ i j, (G i j).intDegree≤0) →
    Q.map (algebraMap K (RatFunc K)) * U.map (parameterShift (1:K))*G=
      T.map (algebraMap K (RatFunc K))*U →
    (∀ i, rationalRowShift G (U i)-x i • U i∈regularRationalRows K β) →
    (∀ i, (RatFunc.X : RatFunc K)⁻¹ • (x i • U i)-
      ∑ k, P.primitiveMatrix i.val k.val • U k∈regularRationalRows K β) →
    (∀ i, x i≠0 → ∀ j, (U i j).intDegree≤2) →
    let V₂ := properQuadraticLeading x U
    let G₀ := regularTransferLeading G
    let G₁ := regularTransferFirstJet G
    Function.Injective V₂.mulVecLin →
    (∀ i j, (V₂*G₀) i j=x i.val*V₂ i j) →
    (∀ (ξ : K) (z : β → K), G₀ *ᵥ z=ξ • z →
      ∀ i, x i.val=ξ → (V₂ *ᵥ (G₁ *ᵥ z)) i=-(2*ξ)*(V₂ *ᵥ z) i) →
    ∃ (ξ : K) (z : β → K), z≠0 ∧ G₀ *ᵥ z=ξ • z ∧
      let eC : I → K := fun i =>
        (fun j => infinityResidue ((rationalRowShift G (U i)-x i • U i) j)) ⬝ᵥ z
      eC∈prefixErrors P.W c ∧ eC≠0 := by
  intro T₀ C₀ e h c hc I x short L U G
  obtain ⟨_,_,comm⟩ := P.first_deficient_columns tri origin top large near short
  exact physicalPrefix_terminal_clock_error_witness P.primitiveMatrix P.x P.W hc comm L U G

theorem ResidualBand.first_deficient_terminal_clock_error_witness
    {κ β : Type*} [Fintype κ] [DecidableEq κ] [Fintype β] [Nonempty β]
    {d g : ℕ} (P : ResidualBand K d g)
    (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (near : 2*g*g+5*g≤d+1) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T₀ (C₀ ⊓ annih P.W)
    let h := g*g+3*g
    let c := g*g+5*g
    let hc : h≤c := by dsimp only [h,c]; omega
    let I := PhysicalPrefix (d+1) c
    let x := fun i : I => P.x i.val
    rowIngress T₀ 0 (e (g-1)+1) (e g)<g →
    ∀ (L : ((I → K) ⧸ prefixErrors P.W c) ≃ₗ[K] (κ → K))
      (U : Matrix I β (RatFunc K)) (G : Matrix β β (RatFunc K)),
    let Q := (L.toLinearMap.comp (prefixErrors P.W c).mkQ).toMatrix'
    let T := (L.toLinearMap.comp (prefixClock P.x P.W c)).toMatrix'
    (∀ i : PhysicalPrefix (d+1) h, ∀ j, (U (physicalPrefixInclusion hc i) j).intDegree≤0) →
    (∀ i j, (G i j).intDegree≤0) →
    Q.map (algebraMap K (RatFunc K)) * U.map (parameterShift (1:K))*G=
      T.map (algebraMap K (RatFunc K))*U →
    (∀ i, rationalRowShift G (U i)-x i • U i∈regularRationalRows K β) →
    (∀ i, (RatFunc.X : RatFunc K)⁻¹ • (x i • U i)-
      ∑ k, P.primitiveMatrix i.val k.val • U k∈regularRationalRows K β) →
    (∀ i, x i≠0 → ∀ j, (U i j).intDegree≤2) →
    let V₂ := properQuadraticLeading x U
    let G₀ := regularTransferLeading G
    let G₁ := regularTransferFirstJet G
    Function.Injective V₂.mulVecLin →
    (∀ i j, (V₂*G₀) i j=x i.val*V₂ i j) →
    (∀ (ξ : K) (z : β → K), G₀ *ᵥ z=ξ • z →
      ∀ i, x i.val=ξ → (V₂ *ᵥ (G₁ *ᵥ z)) i=-(2*ξ)*(V₂ *ᵥ z) i) →
    ∃ (ξ : K) (z : β → K), z≠0 ∧ G₀ *ᵥ z=ξ • z ∧
      let eC : I → K := fun i =>
        (fun j => infinityResidue ((rationalRowShift G (U i)-x i • U i) j)) ⬝ᵥ z
      eC∈prefixErrors P.W c ∧ eC≠0 := by
  exact P.first_deficient_terminal_clock_error_witness_of_two origin top tri (by omega : 2≤g) near

end RKResearch.Certified.Graded.Chronological
