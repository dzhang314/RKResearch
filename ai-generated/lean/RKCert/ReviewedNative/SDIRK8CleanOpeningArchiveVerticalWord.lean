module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalBracket
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentWord
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! At a vertical opening, the rear cut mark and strict hop
become proportional. This single terminal relation propagates
through the four ordinary marks. No middle clock, forward
coefficient, or cofactor enters the resulting rear-bracket zero. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open SmallProjectiveCubicCut IntegralWord ArchiveQ0

variable {R : Type*} [CommRing R]

private theorem signed_empty_head (g v : R) (j : ℕ) (budget : j≤5) :
    signedArchiveFlow g v [] j=moment (rearHead g v) j := by
  have h:=signed_archive_head_basis g v j (by omega)
  change signedArchiveFlow g v [] j=
    a0 g v*(mass (j+1):R)+a1 g v*(mass (j+2):R)+a2 v*(mass (j+3):R)+0*(mass (j+4):R)
  unfold a0 a1 a2
  linear_combination h

private theorem signed_hop_terminal (g v : R) (j : ℕ) (budget : j≤4) :
    signedArchiveFlow g v [none] j=moment (rearHop g v) j := by
  rw [Moment.signed_prefix_hop,signed_empty_head g v (j+1) (by omega),
    signed_empty_head g v j (by omega)]
  change a0 g v*(mass (j+2):R)+a1 g v*(mass (j+3):R)+a2 v*(mass (j+4):R)+0*(mass (j+5):R)
      -g*(a0 g v*(mass (j+1):R)+a1 g v*(mass (j+2):R)+a2 v*(mass (j+3):R)+0*(mass (j+4):R))
    =(-g*a0 g v)*(mass (j+1):R)+(a0 g v-g*a1 g v)*(mass (j+2):R)+
      (a1 g v-g*a2 v)*(mass (j+3):R)+a2 v*(mass (j+4):R)
  ring

private theorem signed_mass_relation (j k : ℕ) (budget : j+k+1≤7) :
    (mass (j+k+1):R)-(k+1:ℕ)*(mass (j+k+2):R)=(j+1:ℕ)*(mass (j+k+2):R) := by
  have h:=congrArg (fun n : ℕ=>(n:R)) (mass_step (j:=j+k+1) budget)
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h ⊢
  linear_combination h

/-- The literal mark at 1-cut acts on the reflected rear head
as minus the shifted clock vector. -/
theorem signed_cut_terminal (g v : R) (j : ℕ) (budget : j≤4) :
    signedArchiveFlow g v [some ⟨1-cut g v,1⟩] j= -moment (rearShift g v) j := by
  rw [Moment.signed_prefix_mark,signed_empty_head g v (j+1) (by omega),
    signed_empty_head g v j (by omega)]
  change (j+1:ℕ)*1*(a0 g v*(mass (j+2):R)+a1 g v*(mass (j+3):R)+
      a2 v*(mass (j+4):R)+0*(mass (j+5):R))-
    (1-cut g v)*(a0 g v*(mass (j+1):R)+a1 g v*(mass (j+2):R)+
      a2 v*(mass (j+3):R)+0*(mass (j+4):R))=
    -((0-cut g v*a0 g v)*(mass (j+1):R)+
      (a0 g v-cut g v*a1 g v)*(mass (j+2):R)+
      (2*a1 g v-cut g v*a2 v)*(mass (j+3):R)+
      (3*a2 v-cut g v*0)*(mass (j+4):R))
  have e0:=signed_mass_relation (R:=R) j 0 (by omega)
  have e1:=signed_mass_relation (R:=R) j 1 (by omega)
  have e2:=signed_mass_relation (R:=R) j 2 (by omega)
  linear_combination -(a0 g v*e0+a1 g v*e1+a2 v*e2)

private theorem vertical_terminal_scale (c : Fin 3) (g v : R) (p : Pair R)
    (j : ℕ) (budget : j≤4)
    (zero : verticalFactor c v=0) (fit : p.x=p.z*(1-cut g v)) :
    signedArchiveFlow g v [some p] j=
      (-(verticalEll c)*p.z)*signedArchiveFlow g v [none] j := by
  have shift : rearShift g v=fun i=>verticalEll c*rearHop g v i := by
    funext i
    rw [rear_shift_vertical_factor g v c i,zero,zero_mul,add_zero]
  have H : moment (rearShift g v) j=verticalEll c*moment (rearHop g v) j := by
    rw [shift]
    unfold moment dotFour
    ring
  calc
    _=p.z*signedArchiveFlow g v [some ⟨1-cut g v,1⟩] j:=by
      simp only [Moment.signed_prefix_mark,fit]
      ring
    _=p.z*(-moment (rearShift g v) j):=by rw [signed_cut_terminal g v j budget]
    _=_:=by rw [H,←signed_hop_terminal g v j budget];ring

private theorem signed_mark_swap (g v : R) (p q : Pair R)
    (w : List (Option (Pair R))) (j : ℕ) :
    signedArchiveFlow g v (some p::some q::w) j=
      signedArchiveFlow g v (some q::some p::w) j := by
  simp only [Moment.signed_prefix_mark]
  ring

private theorem signed_mark_push (g v : R) (p : Pair R) (ps : List (Pair R))
    (w : List (Option (Pair R))) (j : ℕ) :
    signedArchiveFlow g v (some p::(ps.map some++w)) j=
      signedArchiveFlow g v (ps.map some++(some p::w)) j := by
  induction ps generalizing j with
  | nil=>rfl
  | cons a ps ih=>
    simp only [List.map_cons,List.cons_append]
    rw [signed_mark_swap g v p a (ps.map some++w) j]
    rw [Moment.signed_prefix_mark g v a (some p::(ps.map some++w)) j,
      Moment.signed_prefix_mark g v a (ps.map some++(some p::w)) j,ih (j+1),ih j]

private theorem signed_tail_scale (g v c : R) (w t s : List (Option (Pair R))) (j : ℕ)
    (budget : j+w.length≤4)
    (tail : ∀k≤4,signedArchiveFlow g v t k=c*signedArchiveFlow g v s k) :
    signedArchiveFlow g v (w++t) j=c*signedArchiveFlow g v (w++s) j := by
  induction w generalizing j with
  | nil=>
    exact tail j (by simpa only [List.length_nil,Nat.add_zero] using budget)
  | cons a w ih=>
    have e0:=ih j (by simp only [List.length_cons] at budget;omega)
    have e1:=ih (j+1) (by simp only [List.length_cons] at budget;omega)
    cases a with
    | none=>
      simp only [List.cons_append,Moment.signed_prefix_hop,e0,e1]
      ring
    | some p=>
      simp only [List.cons_append,Moment.signed_prefix_mark,e0,e1]
      ring

private def dividedInterior (p : Fin 6→Pair R) (i : Fin 4) : List (Pair R) :=
  ((List.finRange 5).filter (fun j=>decide (j.val≠i.val))).map
    (fun j=>p ⟨j.val,by have h:=j.isLt;omega⟩)

omit [CommRing R] in
private theorem dividedInterior_word (p : Fin 6→Pair R) (i : Fin 4) :
    (dividedInterior p i).map some=archivePairWord p i := by
  simp [dividedInterior,archivePairWord,List.map_map,Function.comp_def]

omit [CommRing R] in
private theorem dividedInterior_length (p : Fin 6→Pair R) (i : Fin 4) :
    (dividedInterior p i).length=4 := by
  fin_cases i <;> rfl

theorem archive_divided_vertical_nodal (c : Fin 3) (g v : R) (p : Fin 6→Pair R) (i : Fin 4)
    (zero : verticalFactor c v=0) (rear : (p 5).x=(p 5).z*(1-cut g v)) :
    let q:=g*(p (archiveOpeningIndex i)).z
    let y:=(p (archiveOpeningIndex i)).z-(p (archiveOpeningIndex i)).x
    let H:=(p 5).z*signedArchiveFlow g v (archivePairWord p i++[none]) 0
    archiveDividedE g v p i=-(verticalEll c)*H ∧
      archiveParameterO g v p i=((3-v)*q-y)*H := by
  let L:=archivePairWord p i
  have len : L.length=4 := by
    change (archivePairWord p i).length=4
    rw [←dividedInterior_word,List.length_map,dividedInterior_length]
  have push : signedArchiveFlow g v (some (p 5)::L) 0=
      signedArchiveFlow g v (L++[some (p 5)]) 0 := by
    have h:=signed_mark_push g v (p 5) (dividedInterior p i) [] 0
    simpa only [List.append_nil,dividedInterior_word] using h
  have tail:=signed_tail_scale g v (-(verticalEll c)*(p 5).z) L [some (p 5)] [none] 0
    (by simpa only [len,Nat.zero_add] using (le_rfl : 4≤4))
    (fun j hj=>vertical_terminal_scale c g v (p 5) j hj zero rear)
  constructor
  · change signedArchiveFlow g v (some (p 5)::L) 0=
      -(verticalEll c)*((p 5).z*signedArchiveFlow g v (L++[none]) 0)
    rw [push,tail]
    ring
  · unfold archiveParameterO
    simp only [rear]
    unfold cut
    ring

/-- Any four-row homogeneous incidence with the rear pair on the
cut is zero at the corresponding exact truncated vertical chart. -/
theorem archive_divided_vertical_row_zero (c : Fin 3) (g v : R) (a : Fin 3→R) (ε : R)
    (p : Fin 6→Pair R) (rho : Pair R) (i : Fin 4) (k : Fin 3)
    (zero : verticalFactor c v=0) (rear : (p 5).x=(p 5).z*(1-cut g v)) :
    archiveDividedRow g v a ε p rho i k=0 := by
  obtain ⟨E,O⟩:=archive_divided_vertical_nodal c g v p i zero rear
  obtain ⟨B,Z⟩:=archive_divided_vertical_brackets_zero c v (g*(p (archiveOpeningIndex i)).z)
    ((p (archiveOpeningIndex i)).z-(p (archiveOpeningIndex i)).x)
    (archiveDividedE g v p i) (archiveParameterO g v p i)
    ((p 5).z*signedArchiveFlow g v (archivePairWord p i++[none]) 0) zero E O
  fin_cases k
  · simp [archiveDividedRow,B]
  · simp [archiveDividedRow,Z]
  · simp [archiveDividedRow,Z]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
