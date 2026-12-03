module

public import RKCert.ReviewedNative.GradedCubicPencilSignatures

@[expose] public section

/-! Actual marked-head pencils at two singleton sites. Both orientations
are stated on the original matrix, without pointwise division. -/
namespace RKResearch.Certified.GradedPathHeight.CubicPencil
open scoped Matrix
variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]
variable {N : Matrix I I R} {b : I→R} {H : ℕ}

def after (N : Matrix I I R) (c v : I→R) : Fin 3→I→R :=
  triple (N *ᵥ v) (N^2 *ᵥ v) (fun i=>c i*(N *ᵥ v) i)
def before (N : Matrix I I R) (c r : I→R) : Fin 3→I→R :=
  triple (r ᵥ* N) (r ᵥ* N^2) (fun i=>(r ᵥ* N) i*c i)

theorem after_start (D : Profile N b H) {a : ℕ} (c v : I→R) (hv : D.Col a v) :
    ∀t,D.Col (a+1) (after N c v t) := by
  have v1 : D.Col (a+1) (N *ᵥ v):=by simpa only [pow_one] using D.col_power hv 1
  have v2:=D.col_power hv 2
  apply triple_forall v1
  · intro i live nz
    have := v2 i live nz
    omega
  · intro i live nz
    change c i*(N *ᵥ v) i≠0 at nz
    exact v1 i live (fun h=>nz (by rw [h,mul_zero]))

theorem before_end (D : Profile N b H) {a : ℕ} (c r : I→R) (hr : D.Row (a+2) r) :
    ∀t,D.Row (a+1) (before N c r t) := by
  have r1 : D.Row (a+1) (r ᵥ* N):=by simpa only [pow_one] using D.row_power (c:=a+1) (n:=1) hr
  have r2:=D.row_power (c:=a) (n:=2) hr
  apply triple_forall r1
  · intro i nz
    obtain ⟨live,h⟩:=r2 i nz
    exact ⟨live,by omega⟩
  · intro i nz
    change (r ᵥ* N) i*c i≠0 at nz
    exact r1 i (fun h=>nz (by rw [h,zero_mul]))

/-- Forward marked column supported on or after k, with the reverse
three cubic inputs ending exactly five levels later before their hops. -/
theorem front_pencil (D : Profile N b H) {k : ℕ} {i j u v : I}
    (mid1 : D.Alone (k+1) u) (mid2 : D.Alone (k+2) v)
    (far1 : D.Alone (k+4) i) (far2 : D.Alone (k+3) j)
    (C C' head r : I→R) (hv : D.Col k head) (hr : D.Row (k+5) r) :
    Profile.pencil3 (fun a e=>rows N C' r i j a ⬝ᵥ after N C head e)=0 :=
  D.adjacent_pencil mid1 mid2 _ _ (rows_end D C' r hr far1 far2) (after_start D C head hv)

/-- Signed-rear marked row terminating by k+5. The forward cubic
columns begin at k+3 and the only common sites are k+3 and k+4. -/
theorem rear_pencil (D : Profile N b H) {k : ℕ} {i j u v : I}
    (near1 : D.Alone (k+1) i) (near2 : D.Alone (k+2) j)
    (mid1 : D.Alone (k+3) u) (mid2 : D.Alone (k+4) v)
    (C C' head z : I→R) (hr : D.Row (k+5) head) (hz : D.Col k z) :
    Profile.pencil3 (fun a e=>before N C' head a ⬝ᵥ cols N C z i j e)=0 :=
  D.adjacent_pencil mid1 mid2 _ _ (before_end D C' head hr) (cols_start D C z hz near1 near2)

end RKResearch.Certified.GradedPathHeight.CubicPencil
