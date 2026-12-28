module
public import RKCert.ReviewedNative.Chronological.FlagCoordinates
public import RKCert.ReviewedNative.Chronological.CellPathBound
import Mathlib.Tactic.NoncommRing

@[expose] public section
namespace RKResearch.Certified.Graded.Chronological
open Module Matrix
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] {n : ℕ}

def WindowArrow.matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X B : Matrix ι ι K) {s t : WindowState} : WindowArrow s t→Matrix ι ι K
  | .clock _ => X
  | .primitive _ => B
  | .enter => 1
  | .enterClock => X
  | .residual => X*B-B*X-B^2

def WindowPath.matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X B : Matrix ι ι K) {s t : WindowState} : WindowPath s t→Matrix ι ι K
  | .nil _ => 1
  | .cons a p => p.matrix X B*a.matrix X B

theorem WindowArrow.matrix_action {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X B : Matrix ι ι K) {s t : WindowState} (a : WindowArrow s t) :
    (a.matrix X B).mulVecLin=a.action X.mulVecLin B.mulVecLin := by
  cases a with
  | clock s => rfl
  | primitive s => rfl
  | enter => exact Matrix.mulVecLin_one
  | enterClock => rfl
  | residual => exact matrix_residual_linear X B

theorem WindowPath.matrix_action {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X B : Matrix ι ι K) {s t : WindowState} (p : WindowPath s t) :
    (p.matrix X B).mulVecLin=p.action X.mulVecLin B.mulVecLin := by
  induction p with
  | nil s => exact Matrix.mulVecLin_one
  | cons a p ih => rw [WindowPath.matrix,Matrix.mulVecLin_mul,ih,WindowArrow.matrix_action]; rfl

theorem diagonal_lower {ι : Type*} [LinearOrder ι] [DecidableEq ι] (x : ι→K) :
    (diagonal x).IsLowerTriangular := fun i j hij=>Matrix.diagonal_apply_ne _ (ne_of_lt hij)

theorem WindowArrow.matrix_lower {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    (X B : Matrix ι ι K) (hX : X.IsLowerTriangular) (hB : B.IsLowerTriangular)
    {s t : WindowState} (a : WindowArrow s t) : (a.matrix X B).IsLowerTriangular := by
  cases a with
  | clock s => exact hX
  | primitive s => exact hB
  | enter => intro i j hij; exact Matrix.one_apply_ne (ne_of_lt hij)
  | enterClock => exact hX
  | residual => exact (hX.mul hB).sub (hB.mul hX) |>.sub (hB.pow 2)

theorem WindowPath.matrix_lower {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    (X B : Matrix ι ι K) (hX : X.IsLowerTriangular) (hB : B.IsLowerTriangular)
    {s t : WindowState} (p : WindowPath s t) : (p.matrix X B).IsLowerTriangular := by
  induction p with
  | nil s => intro i j hij; exact Matrix.one_apply_ne (ne_of_lt hij)
  | cons a p ih => exact ih.mul (a.matrix_lower X B hX hB)

theorem WindowArrow.matrix_interval (a b : ℕ) (x : Fin n→K) (B : Matrix (Fin n) (Fin n) K)
    (hB : B.IsLowerTriangular) {s t : WindowState} (step : WindowArrow s t) :
    intervalMatrix a b (step.matrix (diagonal x) B)=
      step.matrix (diagonal (fun i=>x i.val)) (intervalMatrix a b B) := by
  cases step with
  | clock s => exact intervalMatrix_diag a b x
  | primitive s => rfl
  | enter => exact intervalMatrix_one a b
  | enterClock => exact intervalMatrix_diag a b x
  | residual => exact intervalMatrix_residual a b x B hB

theorem WindowPath.matrix_interval (a b : ℕ) (x : Fin n→K) (B : Matrix (Fin n) (Fin n) K)
    (hB : B.IsLowerTriangular) {s t : WindowState} (p : WindowPath s t) :
    intervalMatrix a b (p.matrix (diagonal x) B)=
      p.matrix (diagonal (fun i=>x i.val)) (intervalMatrix a b B) := by
  induction p with
  | nil s => exact intervalMatrix_one a b
  | cons step p ih =>
    rw [WindowPath.matrix,intervalMatrix_mul a b _ _ (p.matrix_lower _ _ (diagonal_lower x) hB)
      (step.matrix_lower _ _ (diagonal_lower x) hB),ih,step.matrix_interval a b x B hB]
    rfl

theorem WindowArrow.matrix_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (X B : Matrix ι ι K) (e : ι≃κ) {s t : WindowState} (p : WindowArrow s t) :
    Matrix.reindexAlgEquiv K K e (p.matrix X B)=
      p.matrix (Matrix.reindexAlgEquiv K K e X) (Matrix.reindexAlgEquiv K K e B) := by
  cases p <;> simp [WindowArrow.matrix,map_sub,map_mul,map_pow,map_one]

theorem WindowPath.matrix_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (X B : Matrix ι ι K) (e : ι≃κ) {s t : WindowState} (p : WindowPath s t) :
    Matrix.reindexAlgEquiv K K e (p.matrix X B)=
      p.matrix (Matrix.reindexAlgEquiv K K e X) (Matrix.reindexAlgEquiv K K e B) := by
  induction p with
  | nil s => exact map_one _
  | cons a p ih => rw [WindowPath.matrix,map_mul,ih,a.matrix_reindex]; rfl

/-- A lower triangular operator passing between flag levels also
passes between their actual physical sections. -/
theorem sectionSpace_matrix_maps (a b : ℕ) (B : Matrix (Fin n) (Fin n) K)
    (hB : B.IsLowerTriangular) (U V : Submodule K (Fin n→K))
    (h : ∀ z∈U,B.mulVecLin z∈V) :
    ∀ z∈sectionSpace U a b,(intervalMatrix a b B).mulVecLin z∈sectionSpace V a b := by
  rintro _ ⟨w,hw,rfl⟩
  refine ⟨B.mulVecLin w,⟨h _ hw.1,naturalSuffix_lower a B hB w hw.2⟩,?_⟩
  exact intervalRead_mulVec a b B hB w hw.2

theorem sectionSpace_mono {U V : Submodule K (Fin n→K)} (h : U    ≤    V) (a b : ℕ) :
    sectionSpace U a b    ≤    sectionSpace V a b :=
  Submodule.map_mono (inf_le_inf_right _ h)


/-- Any ordered finite cell can be relabelled by Fin without
changing the action, the flag dimensions, or the bin payments. -/
theorem ordered_single_cell_path_bound {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    (D V : ℕ→Submodule K (ι→K)) (x : ι→K) (B : Matrix ι ι K)
    (htri : B.IsLowerTriangular) (hD : Monotone D) (hV : Monotone V)
    (hDV : ∀ i,D i   ≤   V i)
    (hBD : ∀ a z,z∈D a→B.mulVecLin z∈D (a+1))
    (hXD : ∀ a z,z∈D a→(diagonal x).mulVecLin z∈D (a+1))
    (hBV : ∀ a z,z∈V a→B.mulVecLin z∈V (a+1))
    (hXV : ∀ a z,z∈V a→(diagonal x).mulVecLin z∈V (a+1))
    (hQ : ∀ a z,z∈V a→(diagonal x*B-B*diagonal x-B^2).mulVecLin z∈D (a+2))
    (H J T i : ℕ) (hH : 0 < H)
    (hbins : (∀ j,(j+1)*H   ≤   T → ∃ r,j*H   ≤   r ∧ r < (j+1)*H ∧
      (V r=V (r+1) ∧ finrank K (D (r+2))   ≤   finrank K (D r)+J)) ∨
      (∀ j,(j+1)*H   ≤   T → ∃ r,j*H   ≤   r ∧ r < (j+1)*H ∧
      (D r=D (r+1) ∧ finrank K (V (r+1))   ≤   finrank K (V (r-1))+J)))
    {s t : WindowState} (p : WindowPath s t)
    (hgrade : i+p.cost+2*H+(3*J+2)+4   ≤   T)
    (z : ι→K) (hz : z∈match s with | .defect=>D i | .visible=>V i) :
    (p.matrix (diagonal x) B)*ᵥz∈match t with
      | .defect=>D (i+p.cost+2*H+(3*J+2)+4)
      | .visible=>V (i+p.cost+2*H+(3*J+2)+4) := by
  let e := (Fintype.orderIsoFinOfCardEq ι rfl).symm
  let E := LinearEquiv.funCongrLeft K K e.symm.toEquiv
  let R := Matrix.reindexAlgEquiv K K e.toEquiv
  let y := fun j=>x (e.symm j)
  let b := R B
  let d := fun i=>(D i).map E.toLinearMap
  let v := fun i=>(V i).map E.toLinearMap
  have he (M : Matrix ι ι K) (w : ι→K) : (R M).mulVecLin (E w)=E (M.mulVecLin w) := by
    rw [show (R M).mulVecLin=E.toLinearMap.comp (M.mulVecLin.comp E.symm.toLinearMap)
      from reindex_mulVecLin_conjugate e.toEquiv M]
    change E (M.mulVecLin (E.symm (E w)))=_
    rw [E.symm_apply_apply]
  have hx : R (diagonal x)=diagonal y := Matrix.submatrix_diagonal_equiv _ _
  have hq : R (diagonal x*B-B*diagonal x-B^2)=diagonal y*b-b*diagonal y-b^2 := by
    rw [map_sub,map_sub,map_mul,map_mul,map_pow,hx]
  have hd : Monotone d := fun _ _ h=>Submodule.map_mono (hD h)
  have hv : Monotone v := fun _ _ h=>Submodule.map_mono (hV h)
  have hstep (W U : ℕ→Submodule K (ι→K)) (A : Matrix ι ι K) (m : ℕ)
      (h : ∀ a z,z∈W a→A.mulVecLin z∈U (a+m)) :
      ∀ a z,z∈(W a).map E.toLinearMap→(R A).mulVecLin z∈(U (a+m)).map E.toLinearMap := by
    rintro a _ ⟨w,hw,rfl⟩
    change (R A).mulVecLin (E w)∈_
    rw [he]
    exact Submodule.mem_map_of_mem (h a w hw)
  have hbins' : (∀ j,(j+1)*H   ≤   T → ∃ r,j*H   ≤   r ∧ r < (j+1)*H ∧ VStop d v r J) ∨
      (∀ j,(j+1)*H   ≤   T → ∃ r,j*H   ≤   r ∧ r < (j+1)*H ∧ DStop d v r J) := by
    rcases hbins with h|h
    · left
      intro j hj
      obtain ⟨r,hrlo,hrhi,hs,hb⟩ := h j hj
      refine ⟨r,hrlo,hrhi,?_,?_⟩
      · exact congrArg (fun S : Submodule K (ι→K)=>S.map E.toLinearMap) hs
      · change finrank K ((D (r+2)).map E.toLinearMap)   ≤   finrank K ((D r).map E.toLinearMap)+J
        rw [LinearEquiv.finrank_map_eq,LinearEquiv.finrank_map_eq]
        exact hb
    · right
      intro j hj
      obtain ⟨r,hrlo,hrhi,hs,hb⟩ := h j hj
      refine ⟨r,hrlo,hrhi,?_,?_⟩
      · exact congrArg (fun S : Submodule K (ι→K)=>S.map E.toLinearMap) hs
      · change finrank K ((V (r+1)).map E.toLinearMap)   ≤   finrank K ((V (r-1)).map E.toLinearMap)+J
        rw [LinearEquiv.finrank_map_eq,LinearEquiv.finrank_map_eq]
        exact hb
  have hstart : E z∈s.spaceAt d v i := by
    cases s <;> exact Submodule.mem_map_of_mem hz
  have h := single_cell_path_bound d v y b (fun _ _ h=>htri (e.symm.strictMono h)) hd hv
    (fun i=>Submodule.map_mono (hDV i))
    (hstep D D B 1 hBD) (by rw [← hx]; exact hstep D D (diagonal x) 1 hXD)
    (hstep V V B 1 hBV) (by rw [← hx]; exact hstep V V (diagonal x) 1 hXV)
    (by rw [← hq]; exact hstep V D _ 2 hQ)
    H J T i hH hbins' p hgrade (E z) hstart
  rw [← WindowPath.matrix_action,← hx,show b=R B from rfl,← WindowPath.matrix_reindex,he] at h
  cases t <;>
  · obtain ⟨w,hw,hwz⟩ := h
    rw [E.injective hwz] at hw; exact hw


theorem WindowPath.matrix_append {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X B : Matrix ι ι K) {s t u : WindowState} (p : WindowPath s t) (q : WindowPath t u) :
    (p.append q).matrix X B=q.matrix X B*p.matrix X B := by
  induction p with
  | nil s => simp [WindowPath.append,WindowPath.matrix]
  | cons a p ih => rw [WindowPath.append,WindowPath.matrix,ih,WindowPath.matrix,Matrix.mul_assoc]

def stateFlag (D V : ℕ→Submodule K (Fin n→K)) : WindowState→ℕ→Submodule K (Fin n→K)
  | .defect => D
  | .visible => V

theorem stateFlag_mono (D V : ℕ→Submodule K (Fin n→K))
    (hD : Monotone D) (hV : Monotone V) (s : WindowState) : Monotone (stateFlag D V s) := by
  cases s
  · exact hD
  · exact hV

def chartArrow (D V : ℕ→Submodule K (Fin n→K)) (T : ℕ)
    (X B : Matrix (Fin n) (Fin n) K) {s t : WindowState} (a : WindowArrow s t) :=
  (flagBasisMatrix (stateFlag D V t) T)⁻¹*a.matrix X B*flagBasisMatrix (stateFlag D V s) T

def chartPath (D V : ℕ→Submodule K (Fin n→K)) (T : ℕ)
    (X B : Matrix (Fin n) (Fin n) K) {s t : WindowState} (p : WindowPath s t) :=
  (flagBasisMatrix (stateFlag D V t) T)⁻¹*p.matrix X B*flagBasisMatrix (stateFlag D V s) T

theorem chartPath_nil (D V : ℕ→Submodule K (Fin n→K)) (T : ℕ)
    (X B : Matrix (Fin n) (Fin n) K) (s : WindowState) :
    chartPath D V T X B (.nil s)=1 := by
  rw [chartPath,WindowPath.matrix,Matrix.mul_one,Matrix.nonsing_inv_mul _ (flagBasisMatrix_unit _ _)]

theorem chartPath_cons (D V : ℕ→Submodule K (Fin n→K)) (T : ℕ)
    (X B : Matrix (Fin n) (Fin n) K) {s t u : WindowState}
    (a : WindowArrow s t) (p : WindowPath t u) :
    chartPath D V T X B (.cons a p)=chartPath D V T X B p*chartArrow D V T X B a := by
  rw [chartPath,WindowPath.matrix,chartPath,chartArrow]
  have he := Matrix.mul_nonsing_inv (flagBasisMatrix (stateFlag D V t) T) (flagBasisMatrix_unit _ _)
  calc
    _ = (flagBasisMatrix (stateFlag D V u) T)⁻¹*p.matrix X B*
          (flagBasisMatrix (stateFlag D V t) T*(flagBasisMatrix (stateFlag D V t) T)⁻¹)*
          a.matrix X B*flagBasisMatrix (stateFlag D V s) T := by rw [he,Matrix.mul_one]; noncomm_ring
    _ = _ := by noncomm_ring

theorem chartPath_append (D V : ℕ→Submodule K (Fin n→K)) (T : ℕ)
    (X B : Matrix (Fin n) (Fin n) K) {s t u : WindowState}
    (p : WindowPath s t) (q : WindowPath t u) :
    chartPath D V T X B (p.append q)=chartPath D V T X B q*chartPath D V T X B p := by
  rw [chartPath,WindowPath.matrix_append,chartPath,chartPath]
  have he := Matrix.mul_nonsing_inv (flagBasisMatrix (stateFlag D V t) T) (flagBasisMatrix_unit _ _)
  calc
    _ = (flagBasisMatrix (stateFlag D V u) T)⁻¹*q.matrix X B*
          (flagBasisMatrix (stateFlag D V t) T*(flagBasisMatrix (stateFlag D V t) T)⁻¹)*
          p.matrix X B*flagBasisMatrix (stateFlag D V s) T := by rw [he,Matrix.mul_one]; noncomm_ring
    _ = _ := by noncomm_ring

theorem chartPath_lower (D V : ℕ→Submodule K (Fin n→K)) (T : ℕ)
    (X B : Matrix (Fin n) (Fin n) K) (hX : X.IsLowerTriangular) (hB : B.IsLowerTriangular)
    {s t : WindowState} (p : WindowPath s t) :
    (chartPath D V T X B p).IsLowerTriangular :=
  ((flagBasisMatrix_inv_lower _ _).mul (p.matrix_lower _ _ hX hB)).mul (flagBasisMatrix_lower _ _)

theorem chartArrow_lower (D V : ℕ→Submodule K (Fin n→K)) (T : ℕ)
    (X B : Matrix (Fin n) (Fin n) K) (hX : X.IsLowerTriangular) (hB : B.IsLowerTriangular)
    {s t : WindowState} (p : WindowArrow s t) :
    (chartArrow D V T X B p).IsLowerTriangular :=
  ((flagBasisMatrix_inv_lower _ _).mul (p.matrix_lower _ _ hX hB)).mul (flagBasisMatrix_lower _ _)

/-- Each arrow raises its grade by at most two. The special
zero-cost clock transition also advances at most one grade. -/
theorem WindowArrow.grade_two
    (D V : ℕ→Submodule K (Fin n→K)) (X B : Matrix (Fin n) (Fin n) K)
    (hD : Monotone D) (hV : Monotone V) (hDV : ∀ i,D i  ≤  V i)
    (hBD : ∀ a z,z∈D a→B.mulVecLin z∈D (a+1))
    (hXD : ∀ a z,z∈D a→X.mulVecLin z∈D (a+1))
    (hBV : ∀ a z,z∈V a→B.mulVecLin z∈V (a+1))
    (hXV : ∀ a z,z∈V a→X.mulVecLin z∈V (a+1))
    (hQ : ∀ a z,z∈V a→(X*B-B*X-B^2).mulVecLin z∈D (a+2))
    {s t : WindowState} (p : WindowArrow s t) (i : ℕ) (z : Fin n→K)
    (hz : z∈stateFlag D V s i) :
    (p.matrix X B).mulVecLin z∈stateFlag D V t (i+2) := by
  cases p with
  | clock s => cases s
               · exact hD (by omega) (hXD i z hz)
               · exact hV (by omega) (hXV i z hz)
  | primitive s => cases s
                   · exact hD (by omega) (hBD i z hz)
                   · exact hV (by omega) (hBV i z hz)
  | enter =>
    change (1 : Matrix (Fin n) (Fin n) K).mulVecLin z∈V (i+2)
    rw [Matrix.mulVecLin_one]
    exact hV (by omega) (hDV i hz)
  | enterClock => exact hV (by omega) (hDV _ (hXD i z hz))
  | residual => exact hQ i z hz

theorem chartArrow_label_bound
    (D V : ℕ→Submodule K (Fin n→K)) (T : ℕ)
    (X B : Matrix (Fin n) (Fin n) K)
    (hD : Monotone D) (hV : Monotone V) (hDV : ∀ i,D i  ≤  V i)
    (hBD : ∀ a z,z∈D a→B.mulVecLin z∈D (a+1))
    (hXD : ∀ a z,z∈D a→X.mulVecLin z∈D (a+1))
    (hBV : ∀ a z,z∈V a→B.mulVecLin z∈V (a+1))
    (hXV : ∀ a z,z∈V a→X.mulVecLin z∈V (a+1))
    (hQ : ∀ a z,z∈V a→(X*B-B*X-B^2).mulVecLin z∈D (a+2))
    {s t : WindowState} (p : WindowArrow s t) (i j : Fin n)
    (h : chartArrow D V T X B p i j≠0) :
    flagLabel (stateFlag D V t) T i  ≤  flagLabel (stateFlag D V s) T j+2 := by
  let a := flagLabel (stateFlag D V s) T j
  by_cases ha : a+2  ≤  T
  · let w := (flagBasisMatrix (stateFlag D V s) T).col j
    have hw := flagBasisMatrix_col_mem (stateFlag D V s) T (stateFlag_mono D V hD hV s) j a le_rfl
    rw [completedFlag,if_pos (by omega : a  ≤  T)] at hw
    have he := p.grade_two D V X B hD hV hDV hBD hXD hBV hXV hQ a w hw
    have he' : (p.matrix X B).mulVecLin w∈completedFlag (stateFlag D V t) T (a+2) := by
      rw [completedFlag,if_pos ha]
      exact he
    by_contra hn
    have hz := flagBasisMatrix_coord_zero (stateFlag D V t) T (stateFlag_mono D V hD hV t)
      (a+2) _ he' i (lt_of_not_ge hn)
    apply h
    change ((flagBasisMatrix (stateFlag D V t) T)⁻¹*ᵥ
      (p.matrix X B*ᵥ(flagBasisMatrix (stateFlag D V s) T).col j)) i=0 at hz
    rw [Matrix.mulVec_mulVec,← Matrix.mulVec_single_one,Matrix.mulVec_mulVec,Matrix.mulVec_single_one] at hz
    exact hz
  · exact (flagLabel_le_cap (stateFlag D V t) T i).trans (by omega)


/-- A whole chart path within one physical cell pays the single-cell
allowance only once, using the actual section chart. -/
theorem chartPath_cell_bound
    (D V : ℕ→Submodule K (Fin n→K)) (T : ℕ)
    (x : Fin n→K) (B : Matrix (Fin n) (Fin n) K)
    (htri : B.IsLowerTriangular) (hD : Monotone D) (hV : Monotone V)
    (hDV : ∀ i,D i ≤ V i)
    (hBD : ∀ a z,z∈D a→B.mulVecLin z∈D (a+1))
    (hXD : ∀ a z,z∈D a→(diagonal x).mulVecLin z∈D (a+1))
    (hBV : ∀ a z,z∈V a→B.mulVecLin z∈V (a+1))
    (hXV : ∀ a z,z∈V a→(diagonal x).mulVecLin z∈V (a+1))
    (hQ : ∀ a z,z∈V a→(diagonal x*B-B*diagonal x-B^2).mulVecLin z∈D (a+2))
    (H J a b : ℕ) (hH : 0 < H)
    (hbins : let d := fun i=>sectionSpace (D i) a b
             let v := fun i=>sectionSpace (V i) a b
      (∀ j,(j+1)*H ≤ T → ∃ r,j*H ≤ r ∧ r < (j+1)*H ∧
        (v r=v (r+1) ∧ finrank K (d (r+2)) ≤ finrank K (d r)+J)) ∨
      (∀ j,(j+1)*H ≤ T → ∃ r,j*H ≤ r ∧ r < (j+1)*H ∧
        (d r=d (r+1) ∧ finrank K (v (r+1)) ≤ finrank K (v (r-1))+J)))
    {s t : WindowState} (p : WindowPath s t)
    (i j : intervalCoordinates a b n)
    (h : chartPath D V T (diagonal x) B p i.val j.val≠0) :
    flagLabel (stateFlag D V t) T i.val ≤ flagLabel (stateFlag D V s) T j.val+
      p.cost+(2*H+(3*J+2)+4) := by
  let g := flagLabel (stateFlag D V s) T j.val
  let k := g+p.cost+2*H+(3*J+2)+4
  by_cases hk : k ≤ T
  · let d := fun i=>sectionSpace (D i) a b
    let v := fun i=>sectionSpace (V i) a b
    let x₀ := fun i : intervalCoordinates a b n=>x i.val
    let B₀ := intervalMatrix a b B
    let S := flagBasisMatrix (stateFlag D V s) T
    let w := intervalRead a b (S.col j.val)
    have hw : S.col j.val∈stateFlag D V s g := by
      have he := flagBasisMatrix_col_mem (stateFlag D V s) T (stateFlag_mono D V hD hV s) j.val g le_rfl
      rw [completedFlag,if_pos (by dsimp [k] at hk; omega : g ≤ T)] at he
      exact he
    have hwS : S.col j.val∈naturalSuffix a := by
      intro l hl
      have hlj : l < j.val := Fin.lt_def.mpr (by have := j.property.1; omega)
      exact flagBasisMatrix_lower _ _ hlj
    have hstart : w∈match s with | .defect=>d g | .visible=>v g := by
      cases s <;> exact ⟨_,⟨hw,hwS⟩,rfl⟩
    have hd : Monotone d := fun _ _ h=>sectionSpace_mono (hD h) a b
    have hv : Monotone v := fun _ _ h=>sectionSpace_mono (hV h) a b
    have hxd : ∀ c z,z∈d c→(diagonal x₀).mulVecLin z∈d (c+1) := by
      rw [← show intervalMatrix a b (diagonal x)=diagonal x₀ from intervalMatrix_diag a b x]
      exact fun c=>sectionSpace_matrix_maps a b (diagonal x) (diagonal_lower x) _ _ (hXD c)
    have hxv : ∀ c z,z∈v c→(diagonal x₀).mulVecLin z∈v (c+1) := by
      rw [← show intervalMatrix a b (diagonal x)=diagonal x₀ from intervalMatrix_diag a b x]
      exact fun c=>sectionSpace_matrix_maps a b (diagonal x) (diagonal_lower x) _ _ (hXV c)
    have hq : ∀ c z,z∈v c→(diagonal x₀*B₀-B₀*diagonal x₀-B₀^2).mulVecLin z∈d (c+2) := by
      rw [← show intervalMatrix a b (diagonal x*B-B*diagonal x-B^2)=_ from intervalMatrix_residual a b x B htri]
      exact fun c=>sectionSpace_matrix_maps a b _ ((diagonal_lower x |>.mul htri).sub
        (htri.mul (diagonal_lower x)) |>.sub (htri.pow 2)) _ _ (hQ c)
    have he := ordered_single_cell_path_bound d v x₀ B₀ (intervalMatrix_lower a b B htri)
      hd hv (fun i=>sectionSpace_mono (hDV i) a b)
      (fun c=>sectionSpace_matrix_maps a b B htri _ _ (hBD c)) hxd
      (fun c=>sectionSpace_matrix_maps a b B htri _ _ (hBV c)) hxv hq
      H J T g hH hbins p hk w hstart
    have he' : (p.matrix (diagonal x₀) B₀)*ᵥw∈sectionSpace (completedFlag (stateFlag D V t) T k) a b := by
      rw [completedFlag,if_pos hk]
      cases t <;> exact he
    by_contra hn
    have hz := (sectionFlagBasis_chart_iff (stateFlag D V t) T a b k (stateFlag_mono D V hD hV t) _).mp he'
      i (by dsimp [k] at *; omega)
    apply h
    let L := (flagBasisMatrix (stateFlag D V t) T)⁻¹
    have hblock : intervalMatrix a b (chartPath D V T (diagonal x) B p)=
        intervalMatrix a b L * p.matrix (diagonal x₀) B₀ * intervalMatrix a b S := by
      rw [chartPath,intervalMatrix_mul a b _ _ ((flagBasisMatrix_inv_lower _ _).mul
        (p.matrix_lower _ _ (diagonal_lower x) htri)) (flagBasisMatrix_lower _ _),
        intervalMatrix_mul a b _ _ (flagBasisMatrix_inv_lower _ _) (p.matrix_lower _ _ (diagonal_lower x) htri),
        p.matrix_interval a b x B htri]
    change (intervalMatrix a b L*ᵥ(p.matrix (diagonal x₀) B₀*ᵥw)) i=0 at hz
    rw [show w=(intervalMatrix a b S).col j from rfl,Matrix.mulVec_mulVec,← Matrix.mulVec_single_one,
      Matrix.mulVec_mulVec,Matrix.mulVec_single_one,← hblock] at hz
    exact hz
  · have he := flagLabel_le_cap (stateFlag D V t) T i.val
    dsimp [k] at hk
    omega

end
end RKResearch.Certified.Graded.Chronological
