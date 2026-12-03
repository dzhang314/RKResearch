module

public import RKCert.ReviewedNative.GradedAbscissaPowerReads
public import RKCert.ReviewedNative.QuadraticPackedAlignedSum
public import RKCert.ReviewedNative.SDIRK8FourMomentPhysicalAdapter

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart
open MomentWindow QuadraticPackedRead IntegerPolyRootReplay IntegerPolyRootReplay.Packing
variable {K : Type*} [Field K]

theorem exact_frac (n : ℕ) (g z : K) :
    val (atom n [1] []) g z=1/((n+1:ℕ):K) := by
  simp [val,atom,Packing.read,IntegerPolyRootReplay.eval]

theorem zero_atom (g z : K) : val (castP [0]) g z=0:=by simpa only [Int.cast_zero] using int_val 0 g z
theorem one_atom (g z : K) : val (castP [1]) g z=1:=by simpa only [Int.cast_one] using int_val 1 g z

omit [Field K] in
theorem triple_eq {u v : Triple K} (x : u.x=v.x) (y : u.y=v.y) (z : u.z=v.z) : u=v:=by
  cases u;cases v;congr

theorem unit_of_prod {u v : K} (ok : u*v=1) : u≠0:=by
  rintro rfl
  rw [zero_mul] at ok
  exact zero_ne_one ok

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart
