module

public import RKCert.ReviewedNative.SDIRK8SeparatedMarkerCuts
public import RKCert.ReviewedNative.SDIRK8RegionalIntersection

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.PackedCuts
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing RKCert.Portable.SDIRK8DepthSevenRealDiagonals ShiftedWords GradedPathHeight

structure Ticket where
  q : Layout
  first : ℕ
  second : ℕ
deriving DecidableEq

/-- All six marks are physical heights, while each one-dimensional cut is
independently required to avoid both the missing and extra positions. -/
def ValidTicket (missing extra : ℕ) (v : Ticket) : Prop :=
  v.q∈layouts ∧ 0<v.q.a ∧ v.q.a<v.q.k ∧ v.q.k<v.q.l ∧ v.q.l<v.q.d ∧ v.q.d<7 ∧
  v.q.a<v.first ∧ v.first<v.q.l ∧ v.q.k<v.second ∧ v.second<v.q.d ∧
  v.first≠missing ∧ v.first≠extra ∧ v.second≠missing ∧ v.second≠extra ∧
  v.q.a≠missing ∧ v.q.k≠missing ∧ v.q.l≠missing ∧ v.q.d≠missing

instance (m e : ℕ) (v : Ticket) : Decidable (ValidTicket m e v) := by
  unfold ValidTicket
  infer_instance

def pickQuartets : ℕ→ℕ→Ticket×Ticket
  | 1,2 => (⟨⟨2,3,4,5⟩,3,4⟩,⟨⟨2,3,5,6⟩,3,4⟩)
  | 1,3 => (⟨⟨2,3,5,6⟩,4,4⟩,⟨⟨2,4,5,6⟩,4,5⟩)
  | 1,4 => (⟨⟨2,3,4,6⟩,3,5⟩,⟨⟨2,3,5,6⟩,3,5⟩)
  | 1,5 => (⟨⟨2,3,4,5⟩,3,4⟩,⟨⟨2,3,5,6⟩,3,4⟩)
  | 1,6 => (⟨⟨2,3,4,5⟩,3,4⟩,⟨⟨2,3,5,6⟩,3,4⟩)
  | 2,1 => (⟨⟨1,3,4,5⟩,3,4⟩,⟨⟨1,3,5,6⟩,3,4⟩)
  | 2,3 => (⟨⟨1,3,5,6⟩,4,4⟩,⟨⟨1,4,5,6⟩,4,5⟩)
  | 2,4 => (⟨⟨1,3,4,6⟩,3,5⟩,⟨⟨1,3,5,6⟩,3,5⟩)
  | 2,5 => (⟨⟨1,3,4,5⟩,3,4⟩,⟨⟨1,3,5,6⟩,3,4⟩)
  | 2,6 => (⟨⟨1,3,4,5⟩,3,4⟩,⟨⟨1,3,5,6⟩,3,4⟩)
  | 3,1 => (⟨⟨1,2,4,5⟩,2,4⟩,⟨⟨1,2,5,6⟩,2,4⟩)
  | 3,2 => (⟨⟨1,2,5,6⟩,4,4⟩,⟨⟨1,4,5,6⟩,4,5⟩)
  | 3,4 => (⟨⟨1,2,4,6⟩,2,5⟩,⟨⟨1,2,5,6⟩,2,5⟩)
  | 3,5 => (⟨⟨1,2,4,5⟩,2,4⟩,⟨⟨1,2,5,6⟩,2,4⟩)
  | 3,6 => (⟨⟨1,2,4,5⟩,2,4⟩,⟨⟨1,2,5,6⟩,2,4⟩)
  | 4,1 => (⟨⟨1,2,3,5⟩,2,3⟩,⟨⟨1,2,5,6⟩,2,3⟩)
  | 4,2 => (⟨⟨1,2,5,6⟩,3,3⟩,⟨⟨1,3,5,6⟩,3,5⟩)
  | 4,3 => (⟨⟨1,2,3,6⟩,2,5⟩,⟨⟨1,2,5,6⟩,2,5⟩)
  | 4,5 => (⟨⟨1,2,3,5⟩,2,3⟩,⟨⟨1,2,5,6⟩,2,3⟩)
  | 4,6 => (⟨⟨1,2,3,5⟩,2,3⟩,⟨⟨1,2,5,6⟩,2,3⟩)
  | 5,1 => (⟨⟨1,2,3,4⟩,2,3⟩,⟨⟨1,2,4,6⟩,2,3⟩)
  | 5,2 => (⟨⟨1,2,4,6⟩,3,3⟩,⟨⟨1,3,4,6⟩,3,4⟩)
  | 5,3 => (⟨⟨1,2,3,6⟩,2,4⟩,⟨⟨1,2,4,6⟩,2,4⟩)
  | 5,4 => (⟨⟨1,2,3,4⟩,2,3⟩,⟨⟨1,2,4,6⟩,2,3⟩)
  | 5,6 => (⟨⟨1,2,3,4⟩,2,3⟩,⟨⟨1,2,4,6⟩,2,3⟩)
  | 6,1 => (⟨⟨1,2,3,4⟩,2,3⟩,⟨⟨1,2,4,5⟩,2,3⟩)
  | 6,2 => (⟨⟨1,2,4,5⟩,3,3⟩,⟨⟨1,3,4,5⟩,3,4⟩)
  | 6,3 => (⟨⟨1,2,3,5⟩,2,4⟩,⟨⟨1,2,4,5⟩,2,4⟩)
  | 6,4 => (⟨⟨1,2,3,4⟩,2,3⟩,⟨⟨1,2,4,5⟩,2,3⟩)
  | 6,5 => (⟨⟨1,2,3,4⟩,2,3⟩,⟨⟨1,2,4,5⟩,2,3⟩)
  | _,_ => (⟨⟨0,0,0,0⟩,0,0⟩,⟨⟨0,0,0,0⟩,0,0⟩)

theorem all_tickets : ∀ m e : Fin 6,m≠e →
    let r:=pickQuartets (m.val+1) (e.val+1)
    ValidTicket (m.val+1) (e.val+1) r.1 ∧ ValidTicket (m.val+1) (e.val+1) r.2 ∧
      layoutGroup r.1.q≠layoutGroup r.2.q := by decide

variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K] [CharZero K]

theorem true_ticket {A : Matrix I I K} {b : I→K} (ord : HasOrder 8 A b) (g : K)
    (D : Profile (edgeMatrix A g) b 7) {m e : ℕ} (v : Ticket) (good : ValidTicket m e v)
    (clock : ℕ→K)
    (marks : ∀ r,0<r → r<7 → r≠m → ∀ i,D.active i → D.level i=r → nodes A i=clock r)
    (cuts : ∀ r,0<r → r<7 → r≠m → r≠e → ∃ i,D.Alone r i) :
    projection g v.q.a v.q.k v.q.l v.q.d=0 := by
  obtain ⟨leg,oa,ak,kl,ld,dt,as0,sl,kt,td,sm,se,tm,te,am,km,lm,dm⟩:=good
  obtain ⟨i,hi⟩:=cuts v.first (by omega) (by omega) sm se
  obtain ⟨j,hj⟩:=cuts v.second (by omega) (by omega) tm te
  have honest : ∀ r∈[v.q.a,v.q.k,v.q.l,v.q.d],∀ i,D.active i → D.level i=r → nodes A i=clock r := by
    intro r mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact marks _ oa (by omega) am
    · exact marks _ (by omega) (by omega) km
    · exact marks _ (by omega) (by omega) lm
    · exact marks _ (by omega) dt dm
  exact projection_at_legal g _ _ _ _ v.q leg (five_rows_at_marked ord g D clock sl as0 kt td ak ld hi hj honest)

/-- If five interior heights are monochromatic and at least four of
those five are actual singleton cuts, then the only possible diagonal
is a root of this specific degree-nine polynomial. No relation between
unconstrained clocks is used; the source and sink are not marks. -/
theorem marked_forces_ninth {A : Matrix I I K} {b : I→K} (ord : HasOrder 8 A b)
    (width : Fintype.card I≤10) (g : K) (nz : g≠0) (noEight : ∀ j,¬Steps (edgeMatrix A g) b 8 j)
    (D : Profile (edgeMatrix A g) b 7) (m e : Fin 6) (different : m≠e) (clock : ℕ→K)
    (marks : ∀ r,0<r → r<7 → r≠m.val+1 → ∀ i,D.active i → D.level i=r → nodes A i=clock r)
    (cuts : ∀ r,0<r → r<7 → r≠m.val+1 → r≠e.val+1 → ∃ i,D.Alone r i) :
    eval d9 g=0 := by
  obtain ⟨tall,_⟩:=true_finite_projection ord width g noEight
  let r:=pickQuartets (m.val+1) (e.val+1)
  obtain ⟨first,second,ne⟩:=all_tickets m e different
  have left:=true_ticket ord g D r.1 first clock marks cuts
  have right:=true_ticket ord g D r.2 second clock marks cuts
  by_contra nope
  exact incompatible_groups g _ _ ne
    ⟨(region_at g nz tall r.1.q first.1 left).resolve_left nope,
     (region_at g nz tall r.2.q second.1 right).resolve_left nope⟩

end RKResearch.Certified.Graded.IntegralWord.PackedCuts
