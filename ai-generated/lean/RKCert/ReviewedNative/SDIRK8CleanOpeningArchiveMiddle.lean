module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveFourthCofactors
public import RKCert.ReviewedNative.SDIRK8FifthTapSpectral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! The archived homogeneous fourth marks scale the two actual
middle probes by independent row and column factors. Their
ordered clock pairs are fitted before any inverse is attempted. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open SmallProjectiveCubicCut RegularClock ShiftedWords GradedPathHeight.MiddlePencil
open Hybrid

section Ring
variable {R : Type*} [CommRing R]

def archivePairedShift (M : NineCells R) (p q : Pair R) : Two R
  | false,false => M 0 0
  | false,true  => p.z*M 0 1-p.x*M 0 2
  | true,false  => q.z*M 1 0-q.x*M 2 0
  | true,true   => p.z*q.z*M 1 1-p.x*q.z*M 1 2-p.z*q.x*M 2 1+p.x*q.x*M 2 2

theorem archive_homogeneous_shift (M : NineCells R) (p q : Pair R) (a d : R)
    (hp : p.fits a) (hq : q.fits d) (i j : Bool) :
    archivePairedShift M p q i j=
      (if i then q.z else 1)*(if j then p.z else 1)*shifted M a d i j := by
  change p.x=p.z*a at hp
  change q.x=q.z*d at hq
  cases i <;> cases j <;> simp [archivePairedShift,shifted,hp,hq] <;> ring

end Ring

variable {K : Type*} [Field K]

def archiveClockTable (g u v : K) (w : List (Option K)) : Two K :=
  let q:=archivePrimitiveCofactors g u v
  archivePairedShift (archiveCells g u v w) ⟨q 1,q 0⟩ ⟨q 2,q 0⟩

def archiveMiddlePair (g u v : K) (front : Bool) : Pair K :=
  let m:=archiveClockTable g u v []
  let c:=archiveClockTable g u v [some 0]
  let t:=archiveClockTable g u v [none]
  if front then ⟨rowCross t c,rowCross t m⟩ else ⟨colCross t c,colCross t m⟩

variable {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

def originalRegularTable (F : Frame A b g) (w : List (Letter K)) : Two K :=
  Hybrid.table g F.t F.u (regular g (nodes A (F.spine.node 3)))
    (regular g (nodes A (F.spine.node 6))) w

theorem original_regular_shifted (F : Frame A b g) (w : List (Letter K)) :
    shifted (blocks g F.t F.u w) (nodes A (F.spine.node 3)) (1-nodes A (F.spine.node 6))=
      signRow (originalRegularTable F w) := by
  rw [blocks,reflected_words,sub_sub_cancel]
  congr 1
  funext i j
  cases i <;> cases j <;> rfl

variable [CharZero K]

theorem archive_cells_trace_scale (g u v : K) (ng : g≠0)
    (w : List (Option K)) (budget : w.length≤1) :
    archiveCells g u v w=mulNine ((161280:K)/g^6) (blocks g (g*u) (g*v) (w.map (markCode g))) := by
  have raw : archiveRawCells g u v w=
      mulNine ((161280:K)/g^6) (rawCells g (g*u) (g*v) (w.map (markCode g))) := by
    funext i j
    change _=((161280:K)/g^6)*_
    have p:=archive_raw_cells_paid g u v w budget i j
    field_simp [ng]
    linear_combination p
  rw [archiveCells,blocks,raw,reflected_mul]

theorem original_regular_coordinates (F : Frame A b g) (o : HasOrder 8 A b) (h : F.Ends) :
    ClockCoordinates (nodes A (F.spine.node 4)) (nodes A (F.spine.node 5))
      (originalRegularTable F []) (originalRegularTable F [.mark 0])
      (originalRegularTable F [.hop g]) := by
  exact supported_coordinates F o _ _
    (fun j=>by cases j <;> exact (by decide : 3≤3))
    (fun i=>by cases i <;> exact (by decide : 3≤3))
    (FifthTap.front_regular F h) (FifthTap.rear_regular F h)

theorem actual_archive_clock_table_entry (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (w : List (Option K)) (budget : w.length≤1) (i j : Bool) :
    let q:=archivePrimitiveCofactors g (F.t/g) (F.u/g)
    archiveClockTable g (F.t/g) (F.u/g) w i j=
      ((161280:K)/g^6)*(if i then -q 0 else 1)*(if j then q 0 else 1)*
        originalRegularTable F (w.map (markCode g)) i j := by
  let u:=F.t/g
  let v:=F.u/g
  let Q:=archivePrimitiveCofactors g u v
  let p : Pair K:=⟨Q 1,Q 0⟩
  let q : Pair K:=⟨Q 2,Q 0⟩
  let a:=nodes A (F.spine.node 3)
  let d:=1-nodes A (F.spine.node 6)
  let M:=archiveCells g u v w
  let k:=(161280:K)/g^6
  have forms := actual_scaled_archive_cofactors F o lo ng hd (ratioGuard g u v)⁻¹
  change Q 1=a*Q 0 ∧ Q 2=d*Q 0 ∧ Q 3=(a*d)*Q 0 at forms
  have fp : p.fits a := forms.1.trans (mul_comm _ _)
  have fq : q.fits d := forms.2.1.trans (mul_comm _ _)
  have up : g*u=F.t := by change g*(F.t/g)=F.t;rw [mul_comm,div_mul_cancel₀ _ ng]
  have vp : g*v=F.u := by change g*(F.u/g)=F.u;rw [mul_comm,div_mul_cancel₀ _ ng]
  have paid : M=mulNine k (blocks g F.t F.u (w.map (markCode g))) := by
    change archiveCells g u v w=_
    rw [archive_cells_trace_scale g u v ng w budget,up,vp]
  change archivePairedShift M p q i j=k*(if i then -Q 0 else 1)*(if j then Q 0 else 1)*
    originalRegularTable F (w.map (markCode g)) i j
  rw [archive_homogeneous_shift M p q a d fp fq i j,paid,shifted_mul,original_regular_shifted]
  cases i <;> cases j <;> simp [p,q,mulTwo,signRow] <;> ring

/-- These are the unreduced archive pairs for the two consecutive
ordinary middle sites. They are allowed to be (0,0). -/
theorem actual_archive_middle_clock_pairs (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g) :
    let u:=F.t/g
    let v:=F.u/g
    (archiveMiddlePair g u v true).fits (nodes A (F.spine.node 4)) ∧
    (archiveMiddlePair g u v false).fits (nodes A (F.spine.node 5)) := by
  let u:=F.t/g
  let v:=F.u/g
  let Q:=archivePrimitiveCofactors g u v
  let k:=(161280:K)/g^6
  let T:=archiveClockTable g u v [none]
  let T0:=originalRegularTable F [.hop g]
  have entry (w : List (Option K)) (length : w.length≤1) (i j : Bool) :
      archiveClockTable g u v w i j=k*(if i then -Q 0 else 1)*(if j then Q 0 else 1)*
        originalRegularTable F (w.map (markCode g)) i j :=
    actual_archive_clock_table_entry F o lo ng hd w length i j
  have sizeT : ([none] : List (Option K)).length≤1 := by change (1:ℕ)≤1;decide
  have sizeC : ([some 0] : List (Option K)).length≤1 := by change (1:ℕ)≤1;decide
  have sizeM : ([] : List (Option K)).length≤1 := by change (0:ℕ)≤1;decide
  have strict (i j : Bool) : T i j=k*(if i then -Q 0 else 1)*(if j then Q 0 else 1)*T0 i j :=
    entry [none] sizeT i j
  have row (w : List (Option K)) (len : w.length≤1) :
      rowCross T (archiveClockTable g u v w)= -(k^2*Q 0)*rowCross T0
        (originalRegularTable F (w.map (markCode g))) := by
    simp only [rowCross,strict,entry w len,Bool.false_eq_true,ite_false,ite_true]
    ring
  have col (w : List (Option K)) (len : w.length≤1) :
      colCross T (archiveClockTable g u v w)=(k^2*Q 0)*colCross T0
        (originalRegularTable F (w.map (markCode g))) := by
    simp only [colCross,strict,entry w len,Bool.false_eq_true,ite_false,ite_true]
    ring
  have geom:=original_regular_coordinates F o (F.ends o lo ng hd)
  have c4 : rowCross T0 (originalRegularTable F [.mark 0])=
      nodes A (F.spine.node 4)*rowCross T0 (originalRegularTable F []):=geom.row
  have c5 : colCross T0 (originalRegularTable F [.mark 0])=
      nodes A (F.spine.node 5)*colCross T0 (originalRegularTable F []):=geom.column
  constructor
  · change rowCross T (archiveClockTable g u v [some 0])=
      rowCross T (archiveClockTable g u v [])*nodes A (F.spine.node 4)
    rw [row [some 0] sizeC,row [] sizeM]
    change -(k^2*Q 0)*rowCross T0 (originalRegularTable F [.mark 0])=
      (-(k^2*Q 0)*rowCross T0 (originalRegularTable F []))*nodes A (F.spine.node 4)
    rw [c4]
    ring
  · change colCross T (archiveClockTable g u v [some 0])=
      colCross T (archiveClockTable g u v [])*nodes A (F.spine.node 5)
    rw [col [some 0] sizeC,col [] sizeM]
    change (k^2*Q 0)*colCross T0 (originalRegularTable F [.mark 0])=
      ((k^2*Q 0)*colCross T0 (originalRegularTable F []))*nodes A (F.spine.node 5)
    rw [c5]
    ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
