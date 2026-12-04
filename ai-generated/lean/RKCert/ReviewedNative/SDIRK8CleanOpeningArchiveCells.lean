module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveHead
public import RKCert.ReviewedNative.SDIRK8RegularIntegralClockCofactor
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! The balanced archived pairing uses both literal divided-monomial
heads of the original calculation. Its three reflected cell tables are
exactly four times the previously checked native integral tables. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open IntegralWord SmallProjectiveCubicCut ShiftedWords DepthEight.Accelerated
open DepthEight.MarkedCell

section Ring
variable {R : Type*} [CommRing R]

def balancedArchiveFlow (g u v : R) (w : List (Option (Pair R))) :=
  (2*(3*u-2))*signedArchiveFlow g v ([none,some ⟨g*(1+u),1⟩]++w) 0-
    (2*(4*u-(1+2*u-u^2)*(2-u)))*signedArchiveFlow g v ([none,none]++w) 0

private theorem archive_front_prefix (g u v : R) (w : List (Option (Pair R))) :
    signedArchiveFlow g v ([none,some ⟨g*(1+u),1⟩]++w) 0=
      2*signedArchiveFlow g v w 2-(g*(1+u)+g)*signedArchiveFlow g v w 1+
        g^2*(1+u)*signedArchiveFlow g v w 0 := by
  simp [signedArchiveFlow,flow]
  ring

private theorem archive_two_hops (g v : R) (w : List (Option (Pair R))) :
    signedArchiveFlow g v ([none,none]++w) 0=
      signedArchiveFlow g v w 2-2*g*signedArchiveFlow g v w 1+
        g^2*signedArchiveFlow g v w 0 := by
  simp [signedArchiveFlow,flow]
  ring

/-- These are the literal three ordinary head coefficients in the
archived factorial pairing, with no restriction on the word. -/
theorem balanced_archive_divided_head (g u v : R) (w : List (Option (Pair R))) :
    balancedArchiveFlow g u v w=
      2*g^2*u^2*(u-1)*signedArchiveFlow g v w 0-
      2*g*u*(2*u-1)*(u-2)*signedArchiveFlow g v w 1+
      2*(u-1)^2*(u-2)*signedArchiveFlow g v w 2 := by
  unfold balancedArchiveFlow
  rw [archive_front_prefix,archive_two_hops]
  ring

def archiveClockSlot : Fin 3→List (Option R)
  | 0=>[none]
  | 1=>[some 0]
  | _=>[]

def archiveRawCells (g u v : R) (w : List (Option R)) : RegularClock.NineCells R :=
  fun i j=>balancedArchiveFlow g u v (((archiveClockSlot j)++(w++archiveClockSlot i)).map affine)

def archiveCells (g u v : R) (w : List (Option R)) : RegularClock.NineCells R :=
  RegularClock.reflected (archiveRawCells g u v w)

end Ring

variable {K : Type*} [Field K] [CharZero K]

theorem balanced_archive_flow_pays (g u v : K) (w : List (Option K)) (budget : w.length≤3) :
    g^6*balancedArchiveFlow g u v (w.map affine)=
      (161280:K)*trace g (g*u) (g*v) (w.map (markCode g)) := by
  let p : List (Option K):=[none,some (g*(1+u))]
  let q : List (Option K):=[none,none]
  have pLen : (p++w).length≤5 := by simp only [p,List.length_append,List.length_cons,List.length_nil];omega
  have qLen : (q++w).length≤5 := by simp only [q,List.length_append,List.length_cons,List.length_nil];omega
  have pCode : p.map (markCode g)=frontMark g (g*u) := by
    change [Letter.hop g,Letter.mark (g*(1+u))]=[Letter.hop g,Letter.mark (g+g*u)]
    rw [mul_add,mul_one]
  have qCode : q.map (markCode g)=twiceHop g:=rfl
  let A:=signedRawProfile g (g*v) (frontMark g (g*u)++w.map (markCode g))
  let B:=signedRawProfile g (g*v) (twiceHop g++w.map (markCode g))
  let P:=signedArchiveFlow g v (p.map affine++w.map affine) 0
  let Q:=signedArchiveFlow g v (q.map affine++w.map affine) 0
  let k:=4*u-(1+2*u-u^2)*(2-u)
  have paidP : g^3*P=(80640:K)*A := by
    simpa only [P,A,List.map_append,pCode] using signed_archive_flow_pays g v (p++w) pLen
  have paidQ : g^3*Q=(80640:K)*B := by
    simpa only [Q,B,List.map_append,qCode] using signed_archive_flow_pays g v (q++w) qLen
  have once : g^3*balancedArchiveFlow g u v (w.map affine)=
      (161280:K)*((3*u-2)*A-k*B) := by
    change g^3*((2*(3*u-2))*P-(2*k)*Q)=_
    linear_combination (2*(3*u-2))*paidP-(2*k)*paidQ
  have t : trace g (g*u) (g*v) (w.map (markCode g))=
      slope g (g*u)*A-CubicReads.feedCoefficient g (g*u)*B := by
    simp only [A,B,trace,signedRawProfile,List.append_assoc]
    ring
  calc
    _=g^3*(g^3*balancedArchiveFlow g u v (w.map affine)):=by ring
    _=_:=by
      rw [once,t]
      unfold k slope CubicReads.feedCoefficient
      ring

omit [CharZero K] in
private theorem archive_slot_length (i : Fin 3) :
    (archiveClockSlot (R:=K) i).length≤1 := by
  fin_cases i
  · change (1:ℕ)≤1;decide
  · change (1:ℕ)≤1;decide
  · change (0:ℕ)≤1;decide

omit [CharZero K] in
private theorem map_archive_slot (g : K) (i : Fin 3) :
    (archiveClockSlot i).map (markCode g)=RegularClock.slot g i := by
  fin_cases i <;> rfl

theorem archive_raw_cells_paid (g u v : K) (w : List (Option K)) (budget : w.length≤1) (i j : Fin 3) :
    g^6*archiveRawCells g u v w i j=
      (161280:K)*RegularClock.rawCells g (g*u) (g*v) (w.map (markCode g)) i j := by
  have sz : ((archiveClockSlot j)++(w++archiveClockSlot i)).length≤3 := by
    simp only [List.length_append]
    have hi:=archive_slot_length (K:=K) i
    have hj:=archive_slot_length (K:=K) j
    omega
  simpa only [archiveRawCells,RegularClock.rawCells,List.map_append,map_archive_slot] using
    balanced_archive_flow_pays g u v (archiveClockSlot j++(w++archiveClockSlot i)) sz

theorem archive_cells_scale (g u v : K) (ng : g≠0) (M : Fin 3→Fin 3→Cell)
    (w : List (Option K)) (budget : w.length≤1)
    (native : ∀i j,40320*RegularClock.rawCells g (g*u) (g*v) (w.map (markCode g)) i j=
      g^6*DepthEight.MarkedCell.value (M i j) g u v) :
    archiveCells g u v w=RegularClock.mulNine (4:K) (RegularClock.intCells M g u v) := by
  have raw : archiveRawCells g u v w=RegularClock.mulNine (4:K)
      (fun i j=>DepthEight.MarkedCell.value (M i j) g u v) := by
    funext i j
    change _=(4:K)*DepthEight.MarkedCell.value (M i j) g u v
    apply mul_left_cancel₀ (pow_ne_zero 6 ng)
    rw [archive_raw_cells_paid g u v w budget i j]
    linear_combination (4:K)*(native i j)
  rw [archiveCells,raw,RegularClock.reflected_mul,RegularClock.intCells]

theorem archive_regular_cells (g u v : K) (ng : g≠0) :
    archiveCells g u v []=RegularClock.mulNine (4:K) (RegularClock.intCells RegularClock.cellsMass g u v) ∧
    archiveCells g u v [some 0]=RegularClock.mulNine (4:K) (RegularClock.intCells RegularClock.cellsClock g u v) ∧
    archiveCells g u v [none]=RegularClock.mulNine (4:K) (RegularClock.intCells RegularClock.cellsStrict g u v) :=
  ⟨archive_cells_scale g u v ng RegularClock.cellsMass [] (by change (0:ℕ)≤1;decide) (RegularClock.nativeMass g u v),
   archive_cells_scale g u v ng RegularClock.cellsClock [some 0] (by change (1:ℕ)≤1;decide) (RegularClock.nativeClock g u v),
   archive_cells_scale g u v ng RegularClock.cellsStrict [none] (by change (1:ℕ)≤1;decide) (RegularClock.nativeStrict g u v)⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
