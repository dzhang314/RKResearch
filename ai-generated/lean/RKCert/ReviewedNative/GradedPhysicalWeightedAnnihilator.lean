module

public import RKCert.ReviewedNative.GradedProducts
public import RKCert.ReviewedNative.GradedActualRowAnnihilator
public import RKCert.ReviewedNative.GradedCoordinatePivots

@[expose] public section
namespace RKResearch.Certified.Graded.RearRead
open scoped BigOperators Matrix
variable {I K : Type*} [Fintype I] [Field K]

/-- Multiplication of a genuine pure forward feature by the original
output weights produces a dual annihilator row. The diagonal output
matrix does not have to be invertible. -/
theorem weighted_silent {A : Matrix I I K} {b d : I→K} {p j k : ℕ}
    (o : HasOrder p A b) (pay : j+k+1≤p) (pure : d∈zeroSpace A j) :
    (fun i=>b i*d i)∈silentRows A k := by
  apply mem_silent.mpr
  intro x member
  have z:=zeroSpace_mul_treeSpace o (by omega : k+1≤p) pure member
  have paid:=probe_zeroSpace o (k:=0) (by omega : 0+(j+k)+1≤p) z
  change (∑ i,(b i*nodes A i^0)*(d i*x i))=0 at paid
  change (∑ i,(b i*d i)*x i)=0
  simpa only [pow_zero,mul_one,mul_assoc] using paid

/-- Read a rank-one space on one true nonzero pivot. -/
theorem proportional_at_site {U : Submodule K (I→K)} (cap : Module.finrank K U≤1)
    {v w : I→K} (hv : v∈U) (hw : w∈U) {z : I} (nz : v z≠0) :
    w=(w z/v z) • v := by
  let a:=w z/v z
  apply sub_eq_zero.mp
  apply zero_from_coordinate_pivots (n:=1) U (fun _=>z) (fun _=>v) cap (fun _=>hv)
    (fun _=>nz) (fun i j h=>False.elim (by have x:=i.isLt;have y:=j.isLt;omega))
    (U.sub_mem hw (U.smul_mem a hv))
  intro _
  change w z-(w z/v z)*v z=0
  rw [div_mul_cancel₀ _ nz,sub_self]

end RKResearch.Certified.Graded.RearRead
