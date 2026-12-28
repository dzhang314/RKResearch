module
public import RKCert.ReviewedNative.Chronological.MatrixWindowPaths
public import RKCert.ReviewedNative.Chronological.MultiCellJoin

@[expose] public section
namespace RKResearch.Certified.Graded.Chronological
open Module Matrix
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] {n : ℕ}

/-- The aligned-bin hypothesis on a literal physical interval. -/
def CellBins (D V : ℕ→Submodule K (Fin n→K)) (H J T a b : ℕ) : Prop :=
  let d := fun i=>sectionSpace (D i) a b
  let v := fun i=>sectionSpace (V i) a b
  (∀ j,(j+1)*H ≤ T → ∃ r,j*H ≤ r ∧ r < (j+1)*H ∧
    (v r=v (r+1) ∧ finrank K (d (r+2)) ≤ finrank K (d r)+J)) ∨
  (∀ j,(j+1)*H ≤ T → ∃ r,j*H ≤ r ∧ r < (j+1)*H ∧
    (d r=d (r+1) ∧ finrank K (v (r+1)) ≤ finrank K (v (r-1))+J))

/-- Complete weak multicell joining theorem. The partition is
represented by a monotone cell label with its actual contiguous
intervals. The proof uses adapted flag coordinates and groups each
whole within-cell path before charging the next crossing. -/
theorem multicell_path_bound
    (D V : ℕ→Submodule K (Fin n→K)) (x : Fin n→K) (B : Matrix (Fin n) (Fin n) K)
    (htri : B.IsLowerTriangular) (hD : Monotone D) (hV : Monotone V)
    (hDV : ∀ i,D i ≤ V i)
    (hBD : ∀ a z,z∈D a→B.mulVecLin z∈D (a+1))
    (hXD : ∀ a z,z∈D a→(diagonal x).mulVecLin z∈D (a+1))
    (hBV : ∀ a z,z∈V a→B.mulVecLin z∈V (a+1))
    (hXV : ∀ a z,z∈V a→(diagonal x).mulVecLin z∈V (a+1))
    (hQ : ∀ a z,z∈V a→(diagonal x*B-B*diagonal x-B^2).mulVecLin z∈D (a+2))
    (H J T i c₀ : ℕ) (hH : 0 < H)
    (cell : Fin n→ℕ) (hmono : Monotone cell) (hcap : ∀ j,cell j < c₀)
    (lo hi : ℕ→ℕ) (hInterval : ∀ k j,cell j=k ↔ lo k ≤ j.val ∧ j.val < hi k)
    (hbins : ∀ k,k < c₀ → CellBins D V H J T (lo k) (hi k))
    {s t : WindowState} (p : WindowPath s t)
    (hgrade : i+p.cost+c₀*(2*H+(3*J+2)+6) ≤ T)
    (z : Fin n→K) (hz : z∈stateFlag D V s i) :
    (p.matrix (diagonal x) B)*ᵥz∈stateFlag D V t (i+p.cost+c₀*(2*H+(3*J+2)+6)) := by
  let label := fun s=>flagLabel (stateFlag D V s) T
  let fee := 2*H+(3*J+2)+4
  let X := diagonal x
  have hcell {s t : WindowState} (p : WindowPath s t) (i j : Fin n)
      (hij : cell i=cell j) (hn : chartPath D V T X B p i j≠0) :
      label t i ≤ label s j+p.cost+fee := by
    let k := cell i
    have himem := (hInterval k i).mp rfl
    have hj := (hInterval k j).mp hij.symm
    have h := chartPath_cell_bound D V T x B htri hD hV hDV hBD hXD hBV hXV hQ
      H J (lo k) (hi k) hH (hbins k (hcap i)) p ⟨i,himem⟩ ⟨j,hj⟩ hn
    exact h
  have hjoin (u v : Fin n) (hn : chartPath D V T X B p u v≠0) :
      label t u ≤ label s v+p.cost+c₀*(fee+2) := by
    obtain ⟨hc,hl⟩ := multicell_join cell label fee
      (fun {_ _} p=>chartPath D V T X B p) (fun {_ _} a=>chartArrow D V T X B a)
      (chartPath_nil D V T X B) (chartPath_cons D V T X B) (chartPath_append D V T X B)
      (fun p=>cellLower_of_lower cell hmono _ (chartPath_lower D V T X B (diagonal_lower x) htri p))
      (fun a=>cellLower_of_lower cell hmono _ (chartArrow_lower D V T X B (diagonal_lower x) htri a))
      (chartArrow_label_bound D V T X B hD hV hDV hBD hXD hBV hXV hQ) hcell p u v hn
    have hd : cell u-cell v+1 ≤ c₀ := by have := hcap u; omega
    have hfee := Nat.mul_le_mul_left fee hd
    have he : c₀*(fee+2)=fee*c₀+2*c₀ := by rw [Nat.mul_add,Nat.mul_comm c₀ fee,Nat.mul_comm c₀ 2]
    rw [he]
    omega
  let g := i+p.cost+c₀*(fee+2)
  have hg : g ≤ T := by
    dsimp [g,fee]
    convert hgrade using 1 <;> omega
  let S := flagBasisMatrix (stateFlag D V s) T
  let L := (flagBasisMatrix (stateFlag D V t) T)⁻¹
  let w := S⁻¹*ᵥz
  have hzin : z∈completedFlag (stateFlag D V s) T i := by
    rw [completedFlag,if_pos (by omega : i ≤ T)]
    exact hz
  have hw (j : Fin n) (hj : i < label s j) : w j=0 :=
    flagBasisMatrix_coord_zero (stateFlag D V s) T (stateFlag_mono D V hD hV s) i z hzin j hj
  have hout (u : Fin n) (hu : g < label t u) :
      (chartPath D V T X B p*ᵥw) u=0 := by
    change ∑ j,chartPath D V T X B p u j*w j=0
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : i < label s j
    · rw [hw j hj,mul_zero]
    · have hn : chartPath D V T X B p u j=0 := by
        by_contra hn
        have hp := hjoin u j hn
        dsimp [g] at hu
        omega
      rw [hn,zero_mul]
  have hcoord : L*ᵥ(p.matrix X B*ᵥz)=chartPath D V T X B p*ᵥw := by
    rw [chartPath]
    change L*ᵥ(p.matrix X B*ᵥz)=(L*p.matrix X B*S)*ᵥ(S⁻¹*ᵥz)
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mul_assoc (L*p.matrix X B),
      Matrix.mul_nonsing_inv _ (flagBasisMatrix_unit _ _),Matrix.mul_one]
  have hmem : p.matrix X B*ᵥz∈completedFlag (stateFlag D V t) T g := by
    apply (flagBasisMatrix_chart_iff (stateFlag D V t) T (stateFlag_mono D V hD hV t) g _).mpr
    intro u hu
    change (L*ᵥ(p.matrix X B*ᵥz)) u=0
    rw [hcoord]
    exact hout u hu
  rw [completedFlag,if_pos hg] at hmem
  change p.matrix X B*ᵥz∈stateFlag D V t (i+p.cost+c₀*(2*H+(3*J+2)+6))
  convert hmem using 2 <;> dsimp [g,fee] <;> omega

end
end RKResearch.Certified.Graded.Chronological
