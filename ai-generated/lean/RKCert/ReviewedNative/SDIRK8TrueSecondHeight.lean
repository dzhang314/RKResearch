module

public import RKCert.ReviewedNative.SDIRK8CubicShiftedCoordinates
public import RKCert.ReviewedNative.GradedPathHeightSparseDonors

@[expose] public section
namespace RKResearch.Certified.Graded.CubicReads
open ShiftedWords GradedPathHeight GradedPathHeight.Profile
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K}

omit [CharZero K] in
theorem shift_is_first_power (A : Matrix (Fin (s+1)) (Fin (s+1)) K) (g : K) :
    shift A g=edgeMatrix A g *ᵥ 1 := by
  simp only [shift,edgeMatrix,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,nodes]

/-- With a singleton source and first interior true height, all physical
rows at the second height have the same shifted clock, exactly twice
the first. The hypothesis is about graph fibres; zero weights and
skipping strict edges are allowed, and the tested height need not be seven. -/
theorem second_clock_twice {H : ℕ} (o : HasOrder 8 A b) (width : s+1≤10) (low : A.IsLowerTriangular)
    (g : K) (nz : g≠0) (hd : ∀ i,A i i=g) (short : ∀ j,¬Steps (edgeMatrix A g) b (H+1) j)
    {z j i : Fin (s+1)} (source : (forwardProfile short).Alone 0 z)
    (first : (forwardProfile short).Alone 1 j) (ai : (forwardProfile short).active i)
    (li : (forwardProfile short).level i=2) : nodes A i-g=2*(nodes A j-g) := by
  let D:=forwardProfile short
  let N:=edgeMatrix A g
  have arr {k : ℕ} {l : Fin (s+1)} (eq : D.level l=k) : Arrives N k l:=by
    rw [←eq]
    exact incoming_attained H l
  have n1 : shift A g j≠0:=by
    rw [shift_is_first_power]
    exact D.singleton_first_shift source first.1 first.2.1 (arr first.2.1)
  have cover : D.Col 1 (shift A g):=by
    rw [shift_is_first_power]
    simpa only [pow_one] using D.col_power (D.all_col 1) 1
  have law:=congrFun (recenter A g (physical_identities o width low g nz hd).2) i
  have out:=D.next_clock_is_twice first ai li (arr li) cover n1 law
  simpa only [shift,Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one] using out

end RKResearch.Certified.Graded.CubicReads
