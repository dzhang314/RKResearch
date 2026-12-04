module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveCells
public import RKCert.ReviewedNative.SDIRK8PrimitiveClockRows
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! The literal alternating deleted columns in the archive are ordered
by `(1,a,d,a*d)`. This gives the two actual fourth clocks as
homogeneous pairs, including the zero-cofactor case. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open SmallProjectiveCubicCut RegularClock GradedPathHeight.MiddlePencil

section Ring
variable {R : Type*} [CommRing R]

def archiveDeletedColumns (r : Fin 3→Bi R) : Fin 4→R :=
  let col (f : Bi R→R):=Segre.get f (r 0) (r 1) (r 2)
  let a:=col Bi.zz
  let b:=col Bi.xz
  let c:=col Bi.zx
  let d:=col Bi.xx
  ![Segre.det b c d,-Segre.det a c d,Segre.det a b d,-Segre.det a b c]

theorem archived_deleted_columns_signed (r : Fin 3→Bi R) :
    archiveDeletedColumns r=
      ![-Segre.minor3 (r 0) (r 1) (r 2),-Segre.minor1 (r 0) (r 1) (r 2),
        -Segre.minor2 (r 0) (r 1) (r 2),-Segre.minor0 (r 0) (r 1) (r 2)] := by
  funext i
  fin_cases i <;> simp [archiveDeletedColumns,Segre.minor3,Segre.minor1,
    Segre.minor2,Segre.minor0,Segre.det] <;> ring

def scaleBilinear (k : R) (b : Bi R) : Bi R := ⟨k*b.zz,k*b.xz,k*b.zx,k*b.xx⟩

theorem archived_deleted_columns_scale (k : R) (r : Fin 3→Bi R) (i : Fin 4) :
    archiveDeletedColumns (fun j=>scaleBilinear k (r j)) i=
      k^3*archiveDeletedColumns r i := by
  fin_cases i <;> simp [archiveDeletedColumns,scaleBilinear,Segre.get,Segre.det] <;> ring

private theorem scale_corners (k : R) (p q : R→R→R) (eq : ∀ a d,p a d=k*q a d) :
    corners p=scaleBilinear k (corners q) := by
  simp only [corners,scaleBilinear,eq]
  congr 1 <;> ring

private theorem scale_strict_form (k : R) (t : NineCells R) :
    strictForm (mulNine k t)=scaleBilinear (k^2) (strictForm t) := by
  unfold strictForm
  apply scale_corners
  intro a d
  rw [shifted_mul]
  unfold detTwo mulTwo
  ring

private theorem scale_mixed_form (k : R) (m t : NineCells R) :
    mixedForm (mulNine k m) (mulNine k t)=scaleBilinear (k^2) (mixedForm m t) := by
  unfold mixedForm
  apply scale_corners
  intro a d
  rw [shifted_mul,shifted_mul]
  unfold polar mulTwo
  ring

def archiveBilinearRows (g u v : R) : Fin 3→Bi R :=
  let t:=archiveCells g u v [none]
  ![strictForm t,mixedForm (archiveCells g u v []) t,mixedForm (archiveCells g u v [some 0]) t]

def archivedRawClockCofactors (g u v : R) : Fin 4→R :=
  archiveDeletedColumns (archiveBilinearRows g u v)

end Ring

variable {K : Type*} [Field K]

def archivePrimitiveCofactors (g u v : K) : Fin 4→K :=
  fun j=>(ratioGuard g u v)⁻¹*archivedRawClockCofactors g u v j

variable [CharZero K]

theorem archive_bilinear_rows_scale (g u v : K) (ng : g≠0) :
    archiveBilinearRows g u v=fun j=>scaleBilinear ((4:K)^2) (integralRows g u v j) := by
  obtain ⟨m,c,t⟩:=archive_regular_cells g u v ng
  let M:=intCells cellsMass g u v
  let C:=intCells cellsClock g u v
  let T:=intCells cellsStrict g u v
  funext j
  fin_cases j
  · change strictForm (archiveCells g u v [none])=scaleBilinear ((4:K)^2) (strictForm T)
    rw [t]
    exact scale_strict_form 4 T
  · change mixedForm (archiveCells g u v []) (archiveCells g u v [none])=
      scaleBilinear ((4:K)^2) (mixedForm M T)
    rw [m,t]
    exact scale_mixed_form 4 M T
  · change mixedForm (archiveCells g u v [some 0]) (archiveCells g u v [none])=
      scaleBilinear ((4:K)^2) (mixedForm C T)
    rw [c,t]
    exact scale_mixed_form 4 C T

theorem archive_clock_cofactor_scale (g u v : K) (ng : g≠0) (j : Fin 4) :
    archivedRawClockCofactors g u v j=(4:K)^6*archiveDeletedColumns (integralRows g u v) j := by
  unfold archivedRawClockCofactors
  rw [archive_bilinear_rows_scale g u v ng,archived_deleted_columns_scale]
  ring

variable {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

/-- Any common scale respects the two actual fourth clocks, even if
that scale or all four cofactors vanish. This applies to the common
guard deflation as well as to the raw signed cofactors. -/
theorem actual_scaled_archive_cofactors (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g) (k : K) :
    let q:=fun j=>k*archivedRawClockCofactors g (F.t/g) (F.u/g) j
    let a:=nodes A (F.spine.node 3)
    let d:=1-nodes A (F.spine.node 6)
    q 1=a*q 0 ∧ q 2=d*q 0 ∧ q 3=(a*d)*q 0 := by
  let U:=F.t/g
  let V:=F.u/g
  let a:=nodes A (F.spine.node 3)
  let d:=1-nodes A (F.spine.node 6)
  let r:=integralRows g U V
  let m:=archiveDeletedColumns r
  let Q:=archivedRawClockCofactors g U V
  have signed:=archived_deleted_columns_signed r
  obtain ⟨c3,c6,c36⟩:=geometric_minors F o lo ng hd
  have m1 : m 1=a*m 0 := by
    change archiveDeletedColumns r 1=a*archiveDeletedColumns r 0
    rw [signed]
    change -(Segre.minor1 (r 0) (r 1) (r 2))=a*(-Segre.minor3 (r 0) (r 1) (r 2))
    change Segre.minor1 (r 0) (r 1) (r 2)=a*Segre.minor3 (r 0) (r 1) (r 2) at c3
    rw [c3]
    ring
  have m2 : m 2=d*m 0 := by
    change archiveDeletedColumns r 2=d*archiveDeletedColumns r 0
    rw [signed]
    change -(Segre.minor2 (r 0) (r 1) (r 2))=d*(-Segre.minor3 (r 0) (r 1) (r 2))
    change Segre.minor2 (r 0) (r 1) (r 2)=d*Segre.minor3 (r 0) (r 1) (r 2) at c6
    rw [c6]
    ring
  have m3 : m 3=(a*d)*m 0 := by
    change archiveDeletedColumns r 3=(a*d)*archiveDeletedColumns r 0
    rw [signed]
    change -(Segre.minor0 (r 0) (r 1) (r 2))=(a*d)*(-Segre.minor3 (r 0) (r 1) (r 2))
    change Segre.minor0 (r 0) (r 1) (r 2)=a*d*Segre.minor3 (r 0) (r 1) (r 2) at c36
    rw [c36]
    ring
  have sc (j : Fin 4) : Q j=(4:K)^6*m j:=archive_clock_cofactor_scale g U V ng j
  change k*Q 1=a*(k*Q 0) ∧ k*Q 2=d*(k*Q 0) ∧ k*Q 3=(a*d)*(k*Q 0)
  rw [sc 0,sc 1,sc 2,sc 3,m1,m2,m3]
  constructor
  · ring
  constructor <;> ring

theorem actual_archive_primitive_fourths (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g) :
    let q:=archivePrimitiveCofactors g (F.t/g) (F.u/g)
    (⟨q 1,q 0⟩:Pair K).fits (nodes A (F.spine.node 3)) ∧
    (⟨q 0-q 2,q 0⟩:Pair K).fits (nodes A (F.spine.node 6)) ∧
    (q 0=0→q 1=0 ∧ q 2=0 ∧ q 3=0) := by
  let q:=archivePrimitiveCofactors g (F.t/g) (F.u/g)
  let a:=nodes A (F.spine.node 3)
  let c:=nodes A (F.spine.node 6)
  have eq := actual_scaled_archive_cofactors F o lo ng hd (ratioGuard g (F.t/g) (F.u/g))⁻¹
  change q 1=a*q 0 ∧ q 2=(1-c)*q 0 ∧ q 3=(a*(1-c))*q 0 at eq
  obtain ⟨f,h,fh⟩:=eq
  change q 1=q 0*a ∧ q 0-q 2=q 0*c ∧ (q 0=0→q 1=0 ∧ q 2=0 ∧ q 3=0)
  refine ⟨f.trans (mul_comm _ _),?_,?_⟩
  · rw [h]
    ring
  · intro z
    simp only [f,h,fh,z,mul_zero]
    exact ⟨trivial,trivial,trivial⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
