module

public import RKCert.ReviewedNative.Chronological.AnchoredRegularPrefixErrors
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

public section

/-! # Adjust a normalized prefix by its detected ground-field error line -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix

variable {K : Type*} [Field K]

private theorem adjusted_base_mul {I J : Type*} [Fintype I]
    (A : Matrix J I K) (w : I → K) :
    A.map (algebraMap K (RatFunc K)) *ᵥ ((algebraMap K (RatFunc K)) ∘ w)=
      (algebraMap K (RatFunc K)) ∘ (A *ᵥ w) :=
  funext fun i => (RingHom.map_mulVec _ A w i).symm

/-- If a literal detecting prefix is an error line and both of its
physical reads lift to errors, subtract that very line. The only
corrections in the whole physical prefix are the two fixed ground-
field gaps from the lifted reads. -/
theorem physicalPrefix_adjusted_line_equations
    {n a c : ℕ} {κ β : Type*} [Fintype κ] [DecidableEq κ] [Fintype β]
    (M : Matrix (Fin n) (Fin n) K) (tri : ∀ i j, i.val<j.val → M i j=0)
    (x : Fin n → K) (W : Submodule K (Fin n → K)) (ac : a≤c) (a₀ : 0<a)
    (detect : Disjoint (prefixErrors W c) (physicalPrefixRestriction ac).ker)
    (L : ((PhysicalPrefix n c → K) ⧸ prefixErrors W c) ≃ₗ[K] (κ → K))
    (U : Matrix (PhysicalPrefix n c) β (RatFunc K)) (G : Matrix β β (RatFunc K))
    (v vX vB : PhysicalPrefix n c → K)
    (hv : v∈prefixErrors W c) (hX : vX∈prefixErrors W c) (hB : vB∈prefixErrors W c)
    (l : β → RatFunc K) :
    let τ := algebraMap K (RatFunc K)
    let h := physicalPrefixInclusion (n := n) ac
    let C := diagonal (fun i : PhysicalPrefix n c => x i.val)
    let B := M.submatrix (Subtype.val : PhysicalPrefix n c → Fin n) Subtype.val
    let X : RatFunc K := RatFunc.X
    let Q := (L.toLinearMap.comp (prefixErrors W c).mkQ).toMatrix'
    let D := (L.toLinearMap.comp (prefixPrimitive M W c)).toMatrix'
    let T := (L.toLinearMap.comp (prefixClock x W c)).toMatrix'
    T.map τ*U=X • (D.map τ*U) →
    Q.map τ*U.map (parameterShift (1:K))*G=T.map τ*U →
    U.submatrix h id=vecMulVec (τ ∘ v ∘ h) l →
    (C *ᵥ v) ∘ h=vX ∘ h → (B *ᵥ v) ∘ h=vB ∘ h →
    let Z := U-vecMulVec (τ ∘ v) l
    let δ : PhysicalPrefix n c → K := fun i => x i.val*v i-vX i
    let γ : PhysicalPrefix n c → K := fun i => (B *ᵥ v) i-vB i
    ∀ i, rationalRowShift G (Z i)=x i.val • Z i+δ i • l ∧
      rationalRowShift G (Z i)=X • ((∑ k, B i k • Z k)+γ i • l) := by
  classical
  intro τ h C B X Q D T pen trans line xHead bHead Z δ γ
  let I := PhysicalPrefix n c
  let F := PhysicalPrefix n a
  let S := rationalRowShift G
  let R := RatFunc K
  let σ := parameterShift (1:K)
  let out (w : I → K) (s : β → R) := vecMulVec (τ ∘ w) s
  let u := out v l
  let uσ := U.map σ*G
  have ⟨qd,qt⟩ := physicalPrefix_reads_as_products M x W L
  change Q*B=D at qd
  change Q*C=T at qt
  have mulOuter (A : Matrix I I K) (w : I → K) (s : β → R) :
      A.map τ*out w s=out (A *ᵥ w) s := by
    rw [show out w s=vecMulVec (τ ∘ w) s from rfl,Matrix.mul_vecMulVec]
    exact congrArg (fun a => vecMulVec a s) (adjusted_base_mul A w)
  have shiftOuter : u.map σ*G=out v (S l) := by
    have mapO : u.map σ=vecMulVec (τ ∘ v) (σ ∘ l) := by
      ext i j
      change σ (τ (v i)*l j)=τ (v i)*σ (l j)
      rw [map_mul,σ.commutes]
    rw [mapO,Matrix.vecMulVec_mul]
    rfl
  have kill (w : I → K) (hw : w∈prefixErrors W c) (s : β → R) : Q.map τ*out w s=0 := by
    rw [show out w s=vecMulVec (τ ∘ w) s from rfl,Matrix.mul_vecMulVec]
    have r : Q *ᵥ w=0 := by
      rw [LinearMap.toMatrix'_mulVec]
      change L ((prefixErrors W c).mkQ w)=0
      rw [Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero (prefixErrors W c)).mpr hw,map_zero]
    have q : Q.map τ *ᵥ (τ ∘ w)=τ ∘ (Q *ᵥ w) := adjusted_base_mul Q w
    rw [q,r]
    have z : τ ∘ (0 : κ → K)=0 := funext fun _ => map_zero _
    rw [z,Matrix.zero_vecMulVec]
  obtain ⟨E,_,rec,_⟩ := exists_physicalPrefix_error_lift W ac detect
  have rebuild (A₁ A₂ : Matrix I β R) (q₁ : Q.map τ*A₁=0) (q₂ : Q.map τ*A₂=0)
      (head : A₁.submatrix h id=A₂.submatrix h id) : A₁=A₂ := by
    have one := literal_error_matrix_reconstruct h (id : I → I) (prefixErrors W c) L E rec A₁ q₁
    have two := literal_error_matrix_reconstruct h (id : I → I) (prefixErrors W c) L E rec A₂ q₂
    change A₁=E.toMatrix'.map τ*A₁.submatrix h id at one
    change A₂=E.toMatrix'.map τ*A₂.submatrix h id at two
    exact one.trans ((congrArg (fun A => E.toMatrix'.map τ*A) head).trans two.symm)
  have sameShift : uσ.submatrix h id=(u.map σ*G).submatrix h id := by
    ext i j
    change ∑ k, σ (U (h i) k)*G k j=∑ k, σ (u (h i) k)*G k j
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show U (h i) k=u (h i) k from congrArg (fun A : Matrix F β R => A i k) line]
  have sameRead (A : Matrix I I K) (causal : ∀ i j, i.val.val<j.val.val → A i j=0) :
      (A.map τ*U).submatrix h id=(A.map τ*u).submatrix h id := by
    have ca (i j : I) (ij : i.val.val<j.val.val) : A.map τ i j=0 := by
      change τ (A i j)=0
      rw [causal i j ij,map_zero]
    ext i j
    have one := congrFun (physicalPrefix_mulVec_head ac a₀ (A.map τ) ca (fun k => U k j)) i
    have two := congrFun (physicalPrefix_mulVec_head ac a₀ (A.map τ) ca (fun k => u k j)) i
    change ((A.map τ*U).submatrix h id) i j=_ at one
    change ((A.map τ*u).submatrix h id) i j=_ at two
    rw [one,two]
    apply congrArg (fun v => ((A.map τ).submatrix h h *ᵥ v) i)
    funext k
    exact congrArg (fun A : Matrix F β R => A k j) line
  have sameC := sameRead C (by
    intro i j less
    exact Matrix.diagonal_apply_ne _ (fun eq => (Nat.ne_of_lt less) (congrArg (fun k : I => k.val.val) eq)))
  have sameB := sameRead B (fun i j less => tri i.val j.val less)
  have sameErr (w w' : I → K) (eq : w ∘ h=w' ∘ h) (s : β → R) :
      (out w s).submatrix h id=(out w' s).submatrix h id := by
    ext i j
    change τ (w (h i))*s j=τ (w' (h i))*s j
    rw [show w (h i)=w' (h i) from congrFun eq i]
  have shiftEq : uσ-C.map τ*U=out v (S l)-out vX l := by
    apply rebuild
    · rw [Matrix.mul_sub,← Matrix.mul_assoc,trans,← Matrix.mul_assoc,← Matrix.map_mul,qt,sub_self]
    · rw [Matrix.mul_sub,kill v hv,kill vX hX,sub_zero]
    · ext i j
      have es := congrArg (fun A : Matrix F β R => A i j) (sameShift.trans (congrArg (fun A : Matrix I β R => A.submatrix h id) shiftOuter))
      have ec := congrArg (fun A : Matrix F β R => A i j) (sameC.trans (congrArg (fun A : Matrix I β R => A.submatrix h id) (mulOuter C v l)))
      have ew := congrArg (fun A : Matrix F β R => A i j) (sameErr (C *ᵥ v) vX xHead l)
      exact congrArg₂ (fun x y : R => x-y) es (ec.trans ew)
  have penEq : C.map τ*U-X • (B.map τ*U)=out vX l-X • out vB l := by
    apply rebuild
    · rw [Matrix.mul_sub,Matrix.mul_smul,← Matrix.mul_assoc,← Matrix.map_mul,qt,
        ← Matrix.mul_assoc,← Matrix.map_mul,qd,pen,sub_self]
    · rw [Matrix.mul_sub,Matrix.mul_smul,kill vX hX,kill vB hB,smul_zero,sub_zero]
    · ext i j
      have ec := congrArg (fun A : Matrix F β R => A i j) ((sameC.trans (congrArg (fun A : Matrix I β R => A.submatrix h id) (mulOuter C v l))).trans (sameErr (C *ᵥ v) vX xHead l))
      have eb := congrArg (fun A : Matrix F β R => A i j) ((sameB.trans (congrArg (fun A : Matrix I β R => A.submatrix h id) (mulOuter B v l))).trans (sameErr (B *ᵥ v) vB bHead l))
      exact congrArg₂ (fun x y : R => x-X*y) ec eb
  have clockRow (i : I) : (C.map τ*U) i=x i.val • U i := by
    funext j
    exact rationalRead_diagonal_apply (fun i : I => x i.val) (fun k => U k j) i
  have primRow (A : Matrix I β R) (i : I) : (B.map τ*A) i=∑ k, B i k • A k := by
    funext j
    rw [Finset.sum_apply]
    exact rationalRead_apply_sum B (fun k => A k j) i
  have outRow (w : I → K) (s : β → R) (i : I) : out w s i=w i • s := by
    funext j
    change (algebraMap K (RatFunc K)) (w i)*s j=w i • s j
    rw [RatFunc.smul_eq_C_mul,RatFunc.algebraMap_eq_C]
  have zRow (i : I) : Z i=U i-v i • l := by
    change U i-out v l i=_
    rw [outRow]
  have bRow (i : I) : (B.map τ*Z) i=(B.map τ*U) i-(B *ᵥ v) i • l := by
    change (B.map τ*(U-out v l)) i=_
    rw [Matrix.mul_sub,mulOuter]
    change (B.map τ*U) i-out (B *ᵥ v) l i=_
    rw [outRow]
  intro i
  have se := congrFun shiftEq i
  change S (U i)-(C.map τ*U) i=out v (S l) i-out vX l i at se
  rw [clockRow,outRow,outRow] at se
  have pe := congrFun penEq i
  change (C.map τ*U) i-X • (B.map τ*U) i=out vX l i-X • out vB l i at pe
  rw [clockRow,outRow,outRow] at pe
  have sz : S (Z i)=x i.val • U i-vX i • l := by
    rw [zRow,map_sub,map_smul]
    calc
      _ = (S (U i)-x i.val • U i)-v i • S l+x i.val • U i := by abel
      _ = _ := by rw [se]; abel
  refine ⟨?_,?_⟩
  · rw [sz,zRow,smul_sub,smul_smul,show δ i=x i.val*v i-vX i from rfl,sub_smul]
    abel
  · rw [sz,← primRow,bRow,show γ i=(B *ᵥ v) i-vB i from rfl,sub_smul]
    have eq : x i.val • U i - vX i • l=X • (B.map τ*U) i-X • (vB i • l) := by
      calc
        _ = (x i.val • U i-X • (B.map τ*U) i)-vX i • l+X • (B.map τ*U) i := by abel
        _ = _ := by rw [pe]; abel
    rw [eq,← smul_sub]
    congr 1
    abel

end RKResearch.Certified.Graded.Chronological
