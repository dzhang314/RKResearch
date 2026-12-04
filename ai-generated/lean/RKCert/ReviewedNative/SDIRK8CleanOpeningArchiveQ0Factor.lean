module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveFourthCofactors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! The V³(V−1)²(V−2) factor of the first archived cofactor
comes from a single alternating product of rear word functionals.
This payment needs no expanded coefficient table, rank or division. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.ArchiveQ0
open SmallProjectiveCubicCut RegularClock IntegralWord GradedPathHeight.MiddlePencil

variable {R : Type*} [CommRing R]

def rearGuard (v : R) := v^3*(v-1)^2*(v-2)
def cut (g v : R) := g*(3-v)

def a0 (g v : R) := 2*g^2*v^2*(v-1)
def a1 (g v : R) := -2*g*v*(2*v-1)*(v-2)
def a2 (v : R) := 2*(v-1)^2*(v-2)
def rearHead (g v : R) : Fin 4→R := ![a0 g v,a1 g v,a2 v,0]
def rearHop (g v : R) : Fin 4→R :=
  ![-g*a0 g v,a0 g v-g*a1 g v,a1 g v-g*a2 v,a2 v]
def rearClock (g v : R) : Fin 4→R := ![0,a0 g v,2*a1 g v,3*a2 v]
def rearShift (g v : R) : Fin 4→R :=
  fun i=>rearClock g v i-cut g v*rearHead g v i

def dotFour (a b : Fin 4→R) : R :=
  a 0*b 0+a 1*b 1+a 2*b 2+a 3*b 3

def basisMoment (i : Fin 4) (j : ℕ) : R := (mass (j+i.val+1):R)
def moment (p : Fin 4→R) (j : ℕ) : R := dotFour p (fun i=>basisMoment i j)

def readTerminal (g : R) : List (Option (Pair R)) → (ℕ→R) → ℕ → R
  | [],f,j=>f j
  | none::w,f,j=>readTerminal g w f (j+1)-g*readTerminal g w f j
  | some p::w,f,j=>(j+1:ℕ)*p.z*readTerminal g w f (j+1)-p.x*readTerminal g w f j

private theorem read_congr (g : R) (w : List (Option (Pair R))) (f h : ℕ→R) (j : ℕ)
    (agree : ∀ k≤j+w.length,f k=h k) : readTerminal g w f j=readTerminal g w h j := by
  induction w generalizing j with
  | nil => exact agree j (by simp)
  | cons a w ih =>
    have p := ih j (fun k hk=>agree k (by simp only [List.length_cons];omega))
    have q := ih (j+1) (fun k hk=>agree k (by simp only [List.length_cons];omega))
    cases a <;> simp only [readTerminal,p,q]

private theorem read_moment (g : R) (w : List (Option (Pair R))) (p : Fin 4→R) (j : ℕ) :
    readTerminal g w (moment p) j=
      dotFour p (fun i=>readTerminal g w (basisMoment i) j) := by
  induction w generalizing j with
  | nil => rfl
  | cons a w ih =>
    cases a <;> simp only [readTerminal,ih,dotFour] <;> ring

private theorem rear_prepend_hop (g v : R) (w : List (Option (Pair R))) (j : ℕ) :
    signedArchiveFlow g v (none::w) j=
      signedArchiveFlow g v w (j+1)-g*signedArchiveFlow g v w j := by
  simp only [signedArchiveFlow,List.cons_append,flow]
  ring

private theorem rear_prepend_mark (g v : R) (w : List (Option (Pair R))) (j : ℕ) (p : Pair R) :
    signedArchiveFlow g v (some p::w) j=
      (j+1:ℕ)*p.z*signedArchiveFlow g v w (j+1)-p.x*signedArchiveFlow g v w j := by
  simp only [signedArchiveFlow,List.cons_append,flow]
  ring

private theorem signed_read_append (g v : R) (w t : List (Option (Pair R))) (j : ℕ) :
    signedArchiveFlow g v (w++t) j=readTerminal g w (signedArchiveFlow g v t) j := by
  induction w generalizing j with
  | nil => rfl
  | cons a w ih =>
    cases a <;> simp only [List.cons_append,rear_prepend_hop,rear_prepend_mark,readTerminal,ih]

private theorem signed_empty (g v : R) (j : ℕ) (budget : j≤5) :
    signedArchiveFlow g v [] j=moment (rearHead g v) j := by
  have h:=signed_archive_head_basis g v j (by omega)
  change signedArchiveFlow g v [] j=
    a0 g v*(mass (j+1):R)+a1 g v*(mass (j+2):R)+a2 v*(mass (j+3):R)+0*(mass (j+4):R)
  unfold a0 a1 a2
  linear_combination h

private theorem signed_hop (g v : R) (j : ℕ) (budget : j≤4) :
    signedArchiveFlow g v [none] j=moment (rearHop g v) j := by
  rw [rear_prepend_hop,signed_empty g v (j+1) (by omega),signed_empty g v j (by omega)]
  change a0 g v*(mass (j+2):R)+a1 g v*(mass (j+3):R)+a2 v*(mass (j+4):R)+0*_
      -g*(a0 g v*(mass (j+1):R)+a1 g v*(mass (j+2):R)+a2 v*(mass (j+3):R)+0*_)
    =(-g*a0 g v)*(mass (j+1):R)+(a0 g v-g*a1 g v)*(mass (j+2):R)+
      (a1 g v-g*a2 v)*(mass (j+3):R)+a2 v*(mass (j+4):R)
  ring

private theorem mass_relation (j k : ℕ) (budget : j+k+1≤7) :
    (mass (j+k+1):R)-(k+1:ℕ)*(mass (j+k+2):R)=(j+1:ℕ)*(mass (j+k+2):R) := by
  have h:=congrArg (fun n : ℕ=>(n:R)) (mass_step (j:=j+k+1) budget)
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h ⊢
  linear_combination h

private theorem signed_mark (g v : R) (j : ℕ) (budget : j≤4) :
    signedArchiveFlow g v [some ⟨0,1⟩] j=
      moment (fun i=>rearHead g v i-rearClock g v i) j := by
  rw [rear_prepend_mark,signed_empty g v (j+1) (by omega),signed_empty g v j (by omega)]
  change (j+1:ℕ)*1*(a0 g v*(mass (j+2):R)+a1 g v*(mass (j+3):R)+a2 v*(mass (j+4):R)+0*_)
      -0*(a0 g v*(mass (j+1):R)+a1 g v*(mass (j+2):R)+a2 v*(mass (j+3):R)+0*_)
    =(a0 g v-0)*(mass (j+1):R)+(a1 g v-a0 g v)*(mass (j+2):R)+
      (a2 v-2*a1 g v)*(mass (j+3):R)+(0-3*a2 v)*(mass (j+4):R)
  have h0:=mass_relation (R:=R) j 0 (by omega)
  have h1:=mass_relation (R:=R) j 1 (by omega)
  have h2:=mass_relation (R:=R) j 2 (by omega)
  linear_combination -(a0 g v*h0+a1 g v*h1+a2 v*h2)

def headWord (g u : R) : List (Option (Pair R)) := [none,some ⟨g*(1+u),1⟩]
def hopWord (R : Type*) : List (Option (Pair R)) := [none,none]

def preRead (g u : R) (w : List (Option (Pair R))) (i : Fin 4) : R :=
  (2*(3*u-2))*readTerminal g (headWord g u++w) (basisMoment i) 0-
    (2*(4*u-(1+2*u-u^2)*(2-u)))*readTerminal g (hopWord R++w) (basisMoment i) 0

private theorem balanced_basis (g u v : R) (w t : List (Option (Pair R))) (p : Fin 4→R)
    (budget : w.length≤2) (h : ∀k≤4,signedArchiveFlow g v t k=moment p k) :
    balancedArchiveFlow g u v (w++t)=dotFour p (preRead g u w) := by
  have ea : signedArchiveFlow g v ((headWord g u++w)++t) 0=
      dotFour p (fun i=>readTerminal g (headWord g u++w) (basisMoment i) 0) := by
    rw [signed_read_append,read_congr g (headWord g u++w) _ (moment p) 0,read_moment]
    intro k hk
    apply h
    simp only [headWord,List.length_append,List.length_cons,List.length_nil,Nat.zero_add] at hk
    omega
  have eb : signedArchiveFlow g v ((hopWord R++w)++t) 0=
      dotFour p (fun i=>readTerminal g (hopWord R++w) (basisMoment i) 0) := by
    rw [signed_read_append,read_congr g (hopWord R++w) _ (moment p) 0,read_moment]
    intro k hk
    apply h
    simp only [hopWord,List.length_append,List.length_cons,List.length_nil,Nat.zero_add] at hk
    omega
  change (2*(3*u-2))*signedArchiveFlow g v (headWord g u++(w++t)) 0-
    (2*(4*u-(1+2*u-u^2)*(2-u)))*signedArchiveFlow g v (hopWord R++(w++t)) 0=_
  rw [←List.append_assoc,←List.append_assoc,ea,eb]
  simp only [dotFour,preRead]
  ring

def slotRead (g u : R) (w : List (Option R)) (j : Fin 3) : Fin 4→R :=
  preRead g u ((archiveClockSlot j++w).map affine)

private theorem slot_budget (i : Fin 3) : (archiveClockSlot (R:=R) i).length≤1 := by
  fin_cases i
  · change (1:ℕ)≤1; decide
  · change (1:ℕ)≤1; decide
  · change (0:ℕ)≤1; decide

private theorem ordered_cells (g u v : R) (w : List (Option R)) (budget : w.length≤1)
    (j : Fin 3) :
    archiveCells g u v w 0 j=dotFour (rearHop g v) (slotRead g u w j) ∧
    archiveCells g u v w 1 j=dotFour (rearClock g v) (slotRead g u w j) ∧
    archiveCells g u v w 2 j=dotFour (rearHead g v) (slotRead g u w j) := by
  let s:=((archiveClockSlot j)++w).map affine
  have sl : s.length≤2 := by
    have h:=slot_budget (R:=R) j
    simp only [s,List.length_map,List.length_append]
    omega
  have e0:=balanced_basis g u v s [none] (rearHop g v) sl (signed_hop g v)
  have e1:=balanced_basis g u v s [some ⟨0,1⟩] (fun i=>rearHead g v i-rearClock g v i)
    sl (signed_mark g v)
  have e2:=balanced_basis g u v s [] (rearHead g v) sl (fun k h=>signed_empty g v k (by omega))
  have r0 : archiveRawCells g u v w 0 j=dotFour (rearHop g v) (slotRead g u w j) := by
    simpa only [s,slotRead,archiveRawCells,archiveClockSlot,List.map_append,List.append_assoc,
      List.map_cons,List.map_nil,affine] using e0
  have r1 : archiveRawCells g u v w 1 j=
      dotFour (fun i=>rearHead g v i-rearClock g v i) (slotRead g u w j) := by
    simpa only [s,slotRead,archiveRawCells,archiveClockSlot,List.map_append,List.append_assoc,
      List.map_cons,List.map_nil,affine] using e1
  have r2 : archiveRawCells g u v w 2 j=dotFour (rearHead g v) (slotRead g u w j) := by
    simpa only [s,slotRead,archiveRawCells,archiveClockSlot,List.append_nil] using e2
  refine ⟨?_,?_,?_⟩
  · change archiveRawCells g u v w 0 j=_
    exact r0
  · change archiveRawCells g u v w 2 j-archiveRawCells g u v w 1 j=_
    rw [r1,r2]
    unfold dotFour
    ring
  · change archiveRawCells g u v w 2 j=_
    exact r2

/-- The signed archive's three reflected rear reads, with their
literal row order and short word budget. -/
theorem rear_slot_read (g u v : R) (w : List (Option R)) (budget : w.length≤1)
    (j : Fin 3) :
    archiveCells g u v w 0 j=dotFour (rearHop g v) (slotRead g u w j) ∧
    archiveCells g u v w 1 j=dotFour (rearClock g v) (slotRead g u w j) ∧
    archiveCells g u v w 2 j=dotFour (rearHead g v) (slotRead g u w j) :=
  ordered_cells g u v w budget j

def wedge (a b : Fin 4→R) (i j : Fin 4) := a i*b j-a j*b i

def wedgeQuot (g v : R) (a b : Fin 4→R) :=
  (-4*g^5*v)*wedge a b 0 1+(4*g^4*(2*v-1))*wedge a b 0 2-
    (4*g^3*(v-1))*wedge a b 0 3-(12*g^3*(v-1))*wedge a b 1 2+
    (4*g^2*(2*v-3))*wedge a b 1 3-(4*g*(v-2))*wedge a b 2 3

private theorem six_wedges (g v : R) :
    wedge (rearHop g v) (rearShift g v) 0 1=rearGuard v*(-4*g^5*v) ∧
    wedge (rearHop g v) (rearShift g v) 0 2=rearGuard v*(4*g^4*(2*v-1)) ∧
    wedge (rearHop g v) (rearShift g v) 0 3=rearGuard v*(-4*g^3*(v-1)) ∧
    wedge (rearHop g v) (rearShift g v) 1 2=rearGuard v*(-12*g^3*(v-1)) ∧
    wedge (rearHop g v) (rearShift g v) 1 3=rearGuard v*(4*g^2*(2*v-3)) ∧
    wedge (rearHop g v) (rearShift g v) 2 3=rearGuard v*(-4*g*(v-2)) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    simp [wedge,rearHop,rearShift,rearClock,rearHead,rearGuard,cut,a0,a1,a2] <;> ring

def crossRead (p q a b : Fin 4→R) := dotFour p a*dotFour q b-dotFour p b*dotFour q a

private theorem cross_expand (p q a b : Fin 4→R) :
    crossRead p q a b=wedge p q 0 1*wedge a b 0 1+wedge p q 0 2*wedge a b 0 2+
      wedge p q 0 3*wedge a b 0 3+wedge p q 1 2*wedge a b 1 2+
      wedge p q 1 3*wedge a b 1 3+wedge p q 2 3*wedge a b 2 3 := by
  unfold crossRead dotFour wedge
  ring

private theorem cross_factor (g v : R) (a b : Fin 4→R) :
    crossRead (rearHop g v) (rearShift g v) a b=rearGuard v*wedgeQuot g v a b := by
  obtain ⟨h01,h02,h03,h12,h13,h23⟩:=six_wedges g v
  rw [cross_expand,h01,h02,h03,h12,h13,h23]
  unfold wedgeQuot
  ring

def strictQuot (g u v : R) :=
  -wedgeQuot g v (slotRead g u [none] 0) (slotRead g u [none] 2)
def mixedQuot (g u v : R) (w : List (Option R)) :=
  -wedgeQuot g v (slotRead g u w 0) (slotRead g u [none] 2)-
    wedgeQuot g v (slotRead g u [none] 0) (slotRead g u w 2)

/-- The strict pencil evaluated at the reflected clock cut uses a
single ordered cross determinant. -/
theorem strict_column (g u v : R) :
    let t:=strictForm (archiveCells g u v [none])
    t.xz+cut g v*t.xx=rearGuard v*strictQuot g u v := by
  let m:=archiveCells g u v [none]
  let A:=slotRead g u [none] 0
  let B:=slotRead g u [none] 2
  obtain ⟨a0,a1,a2⟩:=ordered_cells g u v [none] (by simp) 0
  obtain ⟨b0,b1,b2⟩:=ordered_cells g u v [none] (by simp) 2
  change (strictForm m).xz+cut g v*(strictForm m).xx=_
  calc
    _= -crossRead (rearHop g v) (rearShift g v) A B := by
      simp only [m,strictForm,corners,shifted,detTwo,a0,a1,a2,b0,b1,b2,
        crossRead,rearShift,dotFour,A,B]
      ring
    _=_:=by rw [cross_factor]; simp only [strictQuot,A,B,mul_neg]

/-- The mixed pencil is the sum of the two ordered cross
determinants. The shared rear exterior product pays the same factor. -/
theorem mixed_column (g u v : R) (w : List (Option R)) (budget : w.length≤1) :
    let m:=mixedForm (archiveCells g u v w) (archiveCells g u v [none])
    m.xz+cut g v*m.xx=rearGuard v*mixedQuot g u v w := by
  let A:=slotRead g u w 0
  let B:=slotRead g u w 2
  let C:=slotRead g u [none] 0
  let D:=slotRead g u [none] 2
  obtain ⟨a0,a1,a2⟩:=ordered_cells g u v w budget 0
  obtain ⟨b0,b1,b2⟩:=ordered_cells g u v w budget 2
  obtain ⟨c0,c1,c2⟩:=ordered_cells g u v [none] (by simp) 0
  obtain ⟨d0,d1,d2⟩:=ordered_cells g u v [none] (by simp) 2
  calc
    _= -crossRead (rearHop g v) (rearShift g v) A D-
        crossRead (rearHop g v) (rearShift g v) C B := by
      simp only [mixedForm,corners,shifted,polar,a0,a1,a2,b0,b1,b2,c0,c1,c2,d0,d1,d2,
        crossRead,rearShift,dotFour,A,B,C,D]
      ring
    _=_:=by rw [cross_factor,cross_factor]; simp only [mixedQuot,A,B,C,D]; ring

def paidColumn (g u v : R) : Segre.Col R :=
  ⟨strictQuot g u v,mixedQuot g u v [],mixedQuot g u v [some 0]⟩

def firstCofactorVQuot (g u v : R) :=
  let r:=archiveBilinearRows g u v
  Segre.det (paidColumn g u v) (Segre.get Bi.zx (r 0) (r 1) (r 2))
    (Segre.get Bi.xx (r 0) (r 1) (r 2))

/-- The literal first archived cofactor has the complete rear
opening factor, including all three multiplicities, over rings. -/
theorem archive_q0_rear_factor (g u v : R) :
    archivedRawClockCofactors g u v 0=rearGuard v*firstCofactorVQuot g u v := by
  let r:=archiveBilinearRows g u v
  let b:=Segre.get Bi.xz (r 0) (r 1) (r 2)
  let c:=Segre.get Bi.zx (r 0) (r 1) (r 2)
  let d:=Segre.get Bi.xx (r 0) (r 1) (r 2)
  let z : Segre.Col R:=⟨b.a+cut g v*d.a,b.b+cut g v*d.b,b.c+cut g v*d.c⟩
  change Segre.det b c d=_
  have pa : z.a=rearGuard v*(paidColumn g u v).a:=strict_column g u v
  have pb : z.b=rearGuard v*(paidColumn g u v).b:=mixed_column g u v [] (by simp)
  have pc : z.c=rearGuard v*(paidColumn g u v).c:=mixed_column g u v [some 0] (by simp)
  calc
    _=Segre.det z c d := by simp only [Segre.det,z]; ring
    _=_:=by simp only [Segre.det,pa,pb,pc,firstCofactorVQuot,c,d]; ring

/-- The diagonal guard is not paid by the rear calculation.
The U-side factor 2U² in the clean quadratic model is not removed. -/
theorem archive_q0_monic_factor (g u v q : R) (diagonal : firstCofactorVQuot g u v=g^4*q) :
    archivedRawClockCofactors g u v 0=(g^4*v^3*(v-1)^2*(v-2))*q := by
  rw [archive_q0_rear_factor,diagonal]
  unfold rearGuard
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.ArchiveQ0
