module
public import RKCert.ReviewedNative.Chronological.DualWindowPath

@[expose] public section
namespace RKResearch.Certified.Graded.Chronological
open Module Matrix
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] {n : ℕ}

def VStop (D V : ℕ→Submodule K (Fin n→K)) (r J : ℕ) : Prop :=
  V r=V (r+1) ∧ finrank K (D (r+2)) ≤ finrank K (D r)+J

def DStop (D V : ℕ→Submodule K (Fin n→K)) (r J : ℕ) : Prop :=
  D r=D (r+1) ∧ finrank K (V (r+1)) ≤ finrank K (V (r-1))+J

def WindowState.spaceAt (D V : ℕ→Submodule K (Fin n→K)) (i : ℕ) : WindowState→Submodule K (Fin n→K)
  | .defect => D i
  | .visible => V i

theorem WindowState.spaceAt_mono (D V : ℕ→Submodule K (Fin n→K))
    (hD : Monotone D) (hV : Monotone V) (s : WindowState) :
    Monotone (fun i=>s.spaceAt D V i) := by
  cases s
  · exact hD
  · exact hV

/-- A full aligned H-bin lies in every 2H-step interval. -/
theorem whole_bin_in_two_bins (H i T : ℕ) (hH : 0 < H) (hT : i+2*H ≤ T) :
    ∃ j : ℕ,i ≤ j*H ∧ (j+1)*H ≤ i+2*H ∧ (j+1)*H ≤ T := by
  let j := (i+H-1)/H
  have hmod := Nat.mod_lt (i+H-1) hH
  have hdiv := Nat.div_add_mod (i+H-1) H
  have hdiv' : j*H+(i+H-1)%H=i+H-1 := by
    dsimp [j]
    simpa only [Nat.mul_comm H ((i+H-1)/H)] using hdiv
  have hmul : (j+1)*H=j*H+H := by rw [Nat.add_mul,one_mul]
  exact ⟨j,by omega,by omega,by omega⟩

/-- One-cell path estimate under the aligned-bin stop hypothesis.
The conservative original join allowance is retained, with the new
weak-triangular polynomial budget m=3J+2. -/
theorem single_cell_path_bound
    (D V : ℕ→Submodule K (Fin n→K)) (x : Fin n→K) (B : Matrix (Fin n) (Fin n) K)
    (htri : B.IsLowerTriangular) (hD : Monotone D) (hV : Monotone V)
    (hDV : ∀ i,D i ≤ V i)
    (hBD : ∀ a z,z∈D a→B.mulVecLin z∈D (a+1))
    (hXD : ∀ a z,z∈D a→(diagonal x).mulVecLin z∈D (a+1))
    (hBV : ∀ a z,z∈V a→B.mulVecLin z∈V (a+1))
    (hXV : ∀ a z,z∈V a→(diagonal x).mulVecLin z∈V (a+1))
    (hQ : ∀ a z,z∈V a→(diagonal x*B-B*diagonal x-B^2).mulVecLin z∈D (a+2))
    (H J T i : ℕ) (hH : 0 < H)
    (hbins : (∀ j,(j+1)*H ≤ T → ∃ r,j*H ≤ r ∧ r < (j+1)*H ∧ VStop D V r J) ∨
      (∀ j,(j+1)*H ≤ T → ∃ r,j*H ≤ r ∧ r < (j+1)*H ∧ DStop D V r J))
    {s t : WindowState} (p : WindowPath s t)
    (hgrade : i+p.cost+2*H+(3*J+2)+4 ≤ T)
    (z : Fin n→K) (hz : z∈s.spaceAt D V i) :
    p.action (diagonal x).mulVecLin B.mulVecLin z∈t.spaceAt D V (i+p.cost+2*H+(3*J+2)+4) := by
  rcases hbins with h|h
  · obtain ⟨j,hlo,hhi,hT⟩ := whole_bin_in_two_bins H i T hH (by omega)
    obtain ⟨r,hrlo,hrhi,hstop,hbudget⟩ := h j hT
    have he := vstop_path_bound D V x B htri hD hV hDV hBD hXD hBV hXV hQ
      r J i hstop (by omega) hbudget p z hz
    change _∈t.spaceAt D V (r+(3*J+2)+1+p.cost) at he
    exact t.spaceAt_mono D V hD hV (by omega) he
  · let a := i+p.cost+(3*J+2)+1
    obtain ⟨j,hlo,hhi,hT⟩ := whole_bin_in_two_bins H a T hH (by dsimp [a]; omega)
    obtain ⟨r,hrlo,hrhi,hstop,hbudget⟩ := h j hT
    have hr1 : 1 ≤ r := by dsimp [a] at hlo; omega
    have he := dstop_path_bound D V x B htri hD hV hDV hBD hXD hBV hXV hQ
      r J i hr1 hstop hbudget p (by dsimp [a] at hlo; omega) z hz
    change _∈t.spaceAt D V (r+1) at he
    exact t.spaceAt_mono D V hD hV (by dsimp [a] at hhi; omega) he

end
end RKResearch.Certified.Graded.Chronological
