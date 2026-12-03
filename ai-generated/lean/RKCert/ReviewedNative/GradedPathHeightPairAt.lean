module

public import RKCert.ReviewedNative.GradedPathHeightAdjacentEdge
public import RKCert.ReviewedNative.GradedPathHeightRetime
public import RKCert.ReviewedNative.GradedPathDistinctClockSites

@[expose] public section
namespace RKResearch.Certified.GradedPathHeight.Profile
variable {I R : Type*} [Zero R] {N : Matrix I I R} {b : I→R} {H : ℕ}

structure PairAt (D : Profile N b H) (k : ℕ) (i j : I) : Prop where
  ne : i≠j
  left : D.active i ∧ D.level i=k
  right : D.active j ∧ D.level j=k
  cover : ∀ x,D.active x → D.level x=k → x=i ∨ x=j

theorem PairAt.flip {D : Profile N b H} {k i j} (P : PairAt D k i j) : PairAt D k j i :=
  ⟨P.ne.symm,P.right,P.left,fun x a l=>(P.cover x a l).symm⟩

theorem pair_from_split [Fintype I] {K : Type*} [Zero K] {D : Profile N b 7} {k : ℕ} {c : I→K}
    (n : D.census k=2) (split : D.SplitClock c k) : ∃ i j,PairAt D k i j ∧ c i≠c j := by
  obtain ⟨i,j,ai,li,aj,lj,dif⟩:=split
  have distinct : i≠j:=fun e=>dif (congrArg c e)
  exact ⟨i,j,⟨distinct,⟨ai,li⟩,⟨aj,lj⟩,fun _ ax lx=>D.two_census_cover n distinct ai li aj lj ax lx⟩,dif⟩

theorem PairAt.raise_lower [DecidableEq I] {D : Profile N b H} {i k h x y} {old : D.level i=k}
    {room : k+1≤H} {free : ∀ j,D.active j → N j i≠0 → D.level j≠k+1} (P : PairAt D h x y)
    (early : h<k) : PairAt (D.raiseOne i k old room free) h x y := by
  have diff {w} (l : D.level w=h) : w≠i:=fun e=>by rw [e,old] at l;omega
  refine ⟨P.ne,⟨P.left.1,?_⟩,⟨P.right.1,?_⟩,?_⟩
  · simpa only [raiseOne,ite_eq_right (diff P.left.2)] using P.left.2
  · simpa only [raiseOne,ite_eq_right (diff P.right.2)] using P.right.2
  · intro j aj lev
    by_cases e : j=i
    · subst j
      change (if i=i then k+1 else D.level i)=h at lev
      rw [ite_eq_left (rfl : i=i)] at lev
      omega
    · exact P.cover _ aj (by simpa only [raiseOne,ite_eq_right e] using lev)

theorem Alone.raise_other [DecidableEq I] {D : Profile N b H} {i k h x} {old : D.level i=k}
    {room : k+1≤H} {free : ∀ j,D.active j → N j i≠0 → D.level j≠k+1} (S : D.Alone h x)
    (left : h≠k) (right : h≠k+1) : (D.raiseOne i k old room free).Alone h x := by
  have nx : x≠i:=fun e=>left ((S.2.1.symm.trans (congrArg D.level e)).trans old)
  refine ⟨S.1,?_,?_⟩
  · simpa only [raiseOne,ite_eq_right nx] using S.2.1
  · intro j aj lev
    by_cases e : j=i
    · subst j
      change (if i=i then k+1 else D.level i)=h at lev
      rw [ite_eq_left (rfl : i=i)] at lev
      exact (right lev.symm).elim
    · exact S.2.2 _ aj (by simpa only [raiseOne,ite_eq_right e] using lev)

theorem PairAt.raise_joins [DecidableEq I] {D : Profile N b H} {i x u k} (P : PairAt D k i x)
    (S : D.Alone (k+1) u) (room : k+1≤H) (free : ∀ j,D.active j → N j i≠0 → D.level j≠k+1) :
    PairAt (D.raiseOne i k P.left.2 room free) (k+1) i u := by
  have ne : i≠u:=fun e=>by have t:=P.left.2;rw [e,S.2.1] at t;omega
  refine ⟨ne,⟨P.left.1,?_⟩,⟨S.1,?_⟩,?_⟩
  · change (if i=i then k+1 else D.level i)=k+1
    rw [ite_eq_left (rfl : i=i)]
  · simpa only [raiseOne,ite_eq_right ne.symm] using S.2.1
  · intro j aj lev
    by_cases e : j=i
    · exact Or.inl e
    · exact Or.inr (S.2.2 j aj (by simpa only [raiseOne,ite_eq_right e] using lev))

end RKResearch.Certified.GradedPathHeight.Profile
