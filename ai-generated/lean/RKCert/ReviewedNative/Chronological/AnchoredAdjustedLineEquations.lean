module

public import RKCert.ReviewedNative.Chronological.AnchoredRegularPrefixErrors
public import RKCert.ReviewedNative.Chronological.RationalAdjustedAffinePair
public import RKCert.ReviewedNative.Chronological.RationalCausalPolynomialProfile
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

public section

/-! # Adjust a normalized prefix by its detected ground-field error line -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module Polynomial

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

/-- An actual visible line with nonzero constant residue and both
physical reads lifting to errors has an independent first adjusted
affine pair. This step needs only the two detecting cuts and the
same normalized transfer, not the full-bank width. -/
theorem physicalPrefix_first_adjusted_affine_pair_of_visible_line
    {n F h c : ℕ} {κ β : Type*} [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β]
    (Fh : F≤h) (hc : h≤c)
    (M : Matrix (Fin n) (Fin n) K) (tri : ∀ i j, i.val<j.val → M i j=0)
    (clk : Fin n → K) (W : Submodule K (Fin n → K))
    (L : ((PhysicalPrefix n c → K) ⧸ prefixErrors W c) ≃ₗ[K] (κ → K))
    (U : Matrix (PhysicalPrefix n c) β (RatFunc K)) (G : Matrix β β (RatFunc K))
    (w : Fin n → K) (hw : w∈W) (wX : Fin n → K) (hwX : wX∈W)
    (p : PhysicalPrefix n F) (hp : w p.val≠0)
    (rank : finrank K (prefixErrors W F)=finrank K (prefixErrors W c))
    (sep : Disjoint (prefixPrimitive M W h).ker (prefixErrors W h)) :
    let I := PhysicalPrefix n c
    let Fp := PhysicalPrefix n F
    let x := fun i : I => clk i.val
    let τ := algebraMap K (RatFunc K)
    let Q := (L.toLinearMap.comp (prefixErrors W c).mkQ).toMatrix'
    let D := (L.toLinearMap.comp (prefixPrimitive M W c)).toMatrix'
    let T := (L.toLinearMap.comp (prefixClock clk W c)).toMatrix'
    let fc := Fh.trans hc
    let hF := physicalPrefixInclusion (n := n) fc
    let l : β → RatFunc K := fun j => τ ((w p.val)⁻¹)*U (hF p) j
    T.map τ*U=(RatFunc.X : RatFunc K) • (D.map τ*U) →
    Q.map τ*U.map (parameterShift (1:K))*G=T.map τ*U →
    (∀ i : PhysicalPrefix n h, ∀ j, (U (physicalPrefixInclusion hc i) j).intDegree≤0) →
    (∀ i j, (G i j).intDegree≤0) → IsUnit G →
    U.submatrix hF id=vecMulVec (τ ∘ (fun i : Fp => w i.val)) l →
    (infinityResidue ∘ l)≠0 →
    (∀ i : Fp, clk i.val*w i.val=wX i.val) →
    (fun i : Fp => w i.val)∈(prefixPrimitive M W F).ker →
    ∃ w∈W, ∃ wX∈W, ∃ wB∈W, ∃ (p i : I) (l f : β → RatFunc K),
      w p.val≠0 ∧ p.val.val < i.val.val ∧ i.val.val < h ∧ f≠0 ∧
      let Z := U-vecMulVec (τ ∘ (fun k : I => w k.val)) l
      let B := M.submatrix (Subtype.val : I → Fin n) Subtype.val
      let X : RatFunc K := RatFunc.X
      let δ : I → K := fun k => x k*w k.val-wX k.val
      let γ : I → K := fun k => (B *ᵥ (fun k : I => w k.val)) k-wB k.val
      let a := B i i
      let A := RatFunc.C (x i)-RatFunc.C a*X
      let N := RatFunc.C (γ i)*X-RatFunc.C (δ i)
      let Δ := x i*γ i-a*δ i
      (∀ k, k.val.val < i.val.val → Z k=0) ∧ (∀ k,
        rationalRowShift G (Z k)=x k • Z k+δ k • l ∧
        rationalRowShift G (Z k)=X • ((∑ j, B k j • Z j)+γ k • l)) ∧
      Δ≠0 ∧ γ i≠0 ∧ l=A • f ∧ Z i=N • f ∧
      parameterShift (1:K) N • rationalRowShift G f=(X*RatFunc.C Δ) • f := by
  classical
  intro I Fp x τ Q D T fc hF l penCol tr regHead regG rationalUnit line resL xEq primF
  let H := PhysicalPrefix n h
  let hH := physicalPrefixInclusion (n := n) hc
  let B : Matrix I I K := M.submatrix Subtype.val Subtype.val
  let Bf : Matrix Fp Fp K := M.submatrix Subtype.val Subtype.val
  let v : I → K := fun i => w i.val
  let vF : Fp → K := fun i => w i.val
  let Z := U-vecMulVec (τ ∘ v) l
  let X : RatFunc K := RatFunc.X
  change U.submatrix hF id=vecMulVec (τ ∘ v ∘ hF) l at line
  have F₀ : 0<F := lt_trans p.property.1 p.property.2
  have detect := prefix_errors_disjoint_of_equal_finrank W fc rank
  have memB : (Bf *ᵥ vF)∈prefixErrors W F :=
    (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp primF)
  obtain ⟨wB,hwB,bEq⟩ := memB
  let vX : I → K := fun i => wX i.val
  let vB : I → K := fun i => wB i.val
  let δ : I → K := fun k => x k*v k-vX k
  let γ : I → K := fun k => (B *ᵥ v) k-vB k
  have readX : ((diagonal x) *ᵥ v) ∘ hF=vX ∘ hF := by
    funext i
    exact (Matrix.mulVec_diagonal x v (hF i)).trans (xEq i)
  have readB : (B *ᵥ v) ∘ hF=vB ∘ hF := by
    have ca (i j : I) (ij : i.val.val<j.val.val) : B i j=0 := tri i.val j.val ij
    exact (physicalPrefix_mulVec_head fc F₀ B ca v).trans bEq.symm
  have eqs := physicalPrefix_adjusted_line_equations M tri clk W fc F₀ detect
    L U G v vX vB ⟨w,hw,rfl⟩ ⟨wX,hwX,rfl⟩ ⟨wB,hwB,rfl⟩ l penCol tr line readX readB
  have row (k : I) : Z k=U k-v k • l := by
    funext j
    change U k j-(algebraMap K (RatFunc K)) (v k)*l j=U k j-v k • l j
    rw [RatFunc.smul_eq_C_mul,RatFunc.algebraMap_eq_C]
  have fzero (k : Fp) : Z (hF k)=0 := by
    funext j
    change U (hF k) j-τ (v (hF k))*l j=0
    exact sub_eq_zero.mpr (congrArg (fun A : Matrix Fp β (RatFunc K) => A k j) line)
  have regL (j : β) : (l j).intDegree≤0 := by
    change ((algebraMap K (RatFunc K)) ((w p.val)⁻¹)*U (hF p) j).intDegree≤0
    rw [RatFunc.algebraMap_eq_C]
    exact rational_intDegree_mul_le_of_nonneg le_rfl (RatFunc.intDegree_C _).le
      (regHead (physicalPrefixInclusion Fh p) j)
  obtain ⟨j,j₀⟩ : ∃ j, infinityResidue (l j)≠0 := by
    by_contra! all
    exact resL (funext all)
  have live : ∃ k : H, Z (hH k)≠0 := by
    by_contra! no
    let LH := (Module.finBasis K ((H → K) ⧸ prefixErrors W h)).equivFun
    let DH := (LH.toLinearMap.comp (prefixPrimitive M W h)).toMatrix'
    let TH := (LH.toLinearMap.comp (prefixClock clk W h)).toMatrix'
    let u := fun k : H => U (hH k) j
    let wH : H → K := fun k => w k.val
    have penH := (rationalPencil_columns_iff_matrix TH DH 0 (U.submatrix hH id)).mpr (by
      simpa only [map_zero,add_zero] using (physicalPrefix_rational_matrix_transfer_restrict
        M tri clk W hc LH L U G penCol tr).1) j
    have reg (k : H) : (u k).intDegree≤0 := regHead k j
    have r := rationalPencil_regular_constant_kernel TH DH u reg penH
    have mul (k : H) : u k=RatFunc.C (wH k)*l j := by
      have eq := congrFun (no k) j
      change U (hH k) j-τ (v (hH k))*l j=0 at eq
      refine (sub_eq_zero.mp eq).trans ?_
      change (algebraMap K (RatFunc K)) (wH k)*l j=RatFunc.C (wH k)*l j
      rw [RatFunc.algebraMap_eq_C]
    have residue : infinityResidue ∘ u=infinityResidue (l j) • wH := by
      funext k
      change infinityResidue (u k)=infinityResidue (l j)*wH k
      rw [mul,infinityResidue_mul (RatFunc.intDegree_C _).le (regL j),infinityResidue_const,mul_comm]
    have chart : infinityResidue ∘ u∈(prefixPrimitive M W h).ker := by
      apply LinearMap.mem_ker.mpr
      apply LH.injective
      rw [map_zero]
      exact (LinearMap.toMatrix'_mulVec (LH.toLinearMap.comp (prefixPrimitive M W h)) _).symm.trans
        (LinearMap.mem_ker.mp r)
    rw [residue] at chart
    have wKer := Submodule.smul_mem (prefixPrimitive M W h).ker
      (infinityResidue (l j))⁻¹ chart
    rw [smul_smul,inv_mul_cancel₀ j₀,one_smul] at wKer
    have bot := Submodule.disjoint_def.mp sep wH wKer ⟨w,hw,rfl⟩
    exact hp (congrFun bot (physicalPrefixInclusion Fh p))
  let Hit (n : ℕ) := ∃ k : I, k.val.val=n ∧ Z k≠0
  obtain ⟨k0,kNZ⟩ := live
  have some : ∃ n, Hit n := ⟨k0.val.val,hH k0,rfl,kNZ⟩
  obtain ⟨i,inFind,i₀⟩ := Nat.find_spec some
  have ih : i.val.val < h := by
    rw [inFind]
    exact (Nat.find_min' some (show Hit k0.val.val from ⟨hH k0,rfl,kNZ⟩)).trans_lt k0.property.2
  have before (k : I) (lt : k.val.val < i.val.val) : Z k=0 := by
    by_contra nk
    exact Nat.not_lt_of_ge (Nat.find_min' some (show Hit k.val.val from ⟨k,rfl,nk⟩)) (inFind ▸ lt)
  have F_le_i : F ≤ i.val.val := by
    by_contra! lt
    exact i₀ (fzero ⟨i.val,i.property.1,lt⟩)
  have p_lt : (hF p).val.val < i.val.val := p.property.2.trans_le F_le_i
  let a := B i i
  let A := RatFunc.C (x i)-RatFunc.C a*X
  let N := RatFunc.C (γ i)*X-RatFunc.C (δ i)
  have bOnly : (∑ k, B i k • Z k)=a • Z i := by
    apply Finset.sum_eq_single i
    · intro k _ ne
      rcases lt_or_gt_of_ne (fun eq => ne (Subtype.ext (Fin.ext eq))) with lt | gt
      · rw [before k lt,smul_zero]
      · rw [show B i k=0 from tri _ _ gt,zero_smul]
    · simp
  have clocks : rationalRowShift G (Z i)=x i • Z i+δ i • l := (eqs i).1
  have pr : rationalRowShift G (Z i)=X • (a • Z i+γ i • l) := by
    have q := (eqs i).2
    change rationalRowShift G (Z i)=X • ((∑ k, B i k • Z k)+γ i • l) at q
    rwa [bOnly] at q
  have linear : A • Z i=N • l := by
    funext k
    have u := congrFun (clocks.symm.trans pr) k
    simp only [Pi.add_apply,Pi.smul_apply,RatFunc.smul_eq_C_mul,smul_eq_mul] at u ⊢
    change (RatFunc.C (x i)-RatFunc.C a*X)*Z i k=(RatFunc.C (γ i)*X-RatFunc.C (δ i))*l k
    calc
      _ = (RatFunc.C (x i)*Z i k+RatFunc.C (δ i)*l k)-
          X*(RatFunc.C a*Z i k)-RatFunc.C (δ i)*l k := by ring
      _ = _ := by rw [u]; ring
  obtain ⟨Δ,α,f,f₀,lf,zf,Sf⟩ := rational_adjusted_affine_pair G rationalUnit regG l (Z i)
    regL resL i₀ (x i) a (γ i) (δ i) linear clocks
  exact ⟨w,hw,wX,hwX,wB,hwB,hF p,i,l,f,hp,p_lt,ih,f₀,before,eqs,Δ,α,lf,zf,Sf⟩

/-- The two independent adjusted affine factors continue through the
literal lower triangular block for the original right row and
transfer. The profile is polynomial on every physical row. -/
theorem physicalPrefix_polynomial_profile_of_adjusted_pair
    {n c : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    (M : Matrix (Fin n) (Fin n) K) (tri : ∀ i j, i.val<j.val → M i j=0)
    (clk : Fin n → K) (U : Matrix (PhysicalPrefix n c) β (RatFunc K))
    (G : Matrix β β (RatFunc K)) (isUnitG : IsUnit G)
    (w wX wB : Fin n → K) (p i : PhysicalPrefix n c) (l f : β → RatFunc K)
    (hp : w p.val≠0) (pi : p.val.val < i.val.val) (f₀ : f≠0) :
    let ρ := algebraMap K[X] (RatFunc K)
    let τ := algebraMap K (RatFunc K)
    let I := PhysicalPrefix n c
    let x := fun k : I => clk k.val
    let B := M.submatrix (Subtype.val : I → Fin n) Subtype.val
    let v : I → K := fun k => w k.val
    let Z := U-vecMulVec (τ ∘ v) l
    let δ : I → K := fun k => x k*v k-wX k.val
    let γ : I → K := fun k => (B *ᵥ v) k-wB k.val
    let a := B i i
    (∀ k, k.val.val < i.val.val → Z k=0) →
    (∀ k, rationalRowShift G (Z k)=x k • Z k+δ k • l ∧
      rationalRowShift G (Z k)=(RatFunc.X : RatFunc K) • ((∑ j, B k j • Z j)+γ k • l)) →
    x i*γ i-a*δ i≠0 → γ i≠0 →
    l=(RatFunc.C (x i)-RatFunc.C a*RatFunc.X) • f →
    Z i=(RatFunc.C (γ i)*RatFunc.X-RatFunc.C (δ i)) • f →
    parameterShift (1:K) (RatFunc.C (γ i)*RatFunc.X-RatFunc.C (δ i)) • rationalRowShift G f=
      (RatFunc.X*RatFunc.C (x i*γ i-a*δ i)) • f →
    ∃ (r : I → K[X]) (a₀ a₁ b₀ b₁ μ ε : K),
      μ≠0 ∧
      U=vecMulVec (ρ ∘ r) f ∧
      r p=C a₀+C a₁*X ∧ r i=C b₀+C b₁*X ∧ a₀*b₁-a₁*b₀≠0 ∧
      ρ (X+C ε) • rationalRowShift G f=(RatFunc.X*RatFunc.C μ) • f := by
  classical
  intro ρ τ I x B v Z δ γ a before eqs Δ₀ γ₀ line adjust shifted
  let Δ := x i*γ i-a*δ i
  let s := C (x i)-C a*X
  let t := C (γ i)*X-C (δ i)
  let Δ := x i*γ i-a*δ i
  let μ := Δ/γ i
  let ε := 1-δ i/γ i
  have μ₀ : μ≠0 := div_ne_zero Δ₀ γ₀
  have sMap : ρ s=RatFunc.C (x i)-RatFunc.C a*RatFunc.X := by
    change (algebraMap K[X] (RatFunc K)) (C (x i)-C a*X)=_
    rw [map_sub,map_mul,RatFunc.algebraMap_C,RatFunc.algebraMap_C]
    rfl
  have tMap : ρ t=RatFunc.C (γ i)*RatFunc.X-RatFunc.C (δ i) := by
    change (algebraMap K[X] (RatFunc K)) (C (γ i)*X-C (δ i))=_
    rw [map_sub,map_mul,RatFunc.algebraMap_C,RatFunc.algebraMap_C]
    rfl
  have ls : l=ρ s • f := by rw [sMap]; exact line
  have scalar := rational_affine_pair_scalar_monic G f (γ i) (δ i) Δ γ₀ shifted
  have sep : Function.Injective (fun k : I => k.val.val) := fun _ _ e => Subtype.ext (Fin.ext e)
  have eqs' : ∀ k, rationalRowShift G (Z k)=x k • Z k+δ k • (ρ s • f) ∧
      rationalRowShift G (Z k)=(RatFunc.X : RatFunc K) • ((∑ j, B k j • Z j)+γ k • (ρ s • f)) := by
    intro k
    rw [← ls]
    exact eqs k
  obtain ⟨z,ez⟩ := causal_rational_polynomial_profile (fun k : I => k.val.val) sep B
    (fun k j h => tri k.val j.val h) x δ γ Z G isUnitG f f₀ s μ ε μ₀ scalar eqs'
  let r : I → K[X] := fun k => C (v k)*s+z k
  have uprofile : U=vecMulVec (ρ ∘ r) f := by
    ext k j
    have e := congrFun (ez k) j
    change U k j-τ (v k)*l j=ρ (z k)*f j at e
    have a := congrFun ls j
    change l j=ρ s*f j at a
    change U k j=ρ (C (v k)*s+z k)*f j
    have coeff : ρ (C (v k))=τ (v k) := RatFunc.algebraMap_C (v k)
    rw [map_add,map_mul,coeff]
    rw [a] at e
    exact (sub_eq_iff_eq_add.mp e).trans (by ring)
  have unique {a b : K[X]} (same : ρ a • f=ρ b • f) : a=b := by
    obtain ⟨j,j₀⟩ : ∃ j, f j≠0 := by
      by_contra! no
      exact f₀ (funext no)
    apply FaithfulSMul.algebraMap_injective K[X] (RatFunc K)
    exact mul_right_cancel₀ j₀ (congrFun same j)
  have zp : z p=0 := by
    apply unique
    have h : Z p=0 := before p pi
    rw [← ez p,h,map_zero,zero_smul]
  have zi : z i=t := by
    apply unique
    rw [← ez i,tMap]
    exact adjust
  let a₀ := v p*x i
  let a₁ := -(v p*a)
  let b₀ := v i*x i-δ i
  let b₁ := γ i-v i*a
  refine ⟨r,a₀,a₁,b₀,b₁,μ,ε,μ₀,uprofile,?_,?_,?_,scalar⟩
  · dsimp only [r,a₀,a₁,s]
    rw [zp,add_zero,map_neg,map_mul,map_mul]
    ring
  · dsimp only [r,b₀,b₁,s]
    rw [zi]
    dsimp only [t]
    simp only [map_mul,map_sub]
    ring
  · have eq : a₀*b₁-a₁*b₀=v p*Δ := by dsimp only [a₀,a₁,b₀,b₁,Δ]; ring
    rw [eq]
    exact mul_ne_zero hp Δ₀

end RKResearch.Certified.Graded.Chronological
