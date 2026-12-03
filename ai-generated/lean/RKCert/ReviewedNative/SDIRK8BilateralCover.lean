module

public import RKCert.ReviewedNative.SDIRK8BilateralFrame
public import RKCert.ReviewedNative.SDIRK8NoDoubleOneTwo
public import RKCert.ReviewedNative.SDIRK8ThirdHeightMean
public import RKCert.ReviewedNative.SDIRK8SignedSingleFeed

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Bilateral
open GradedPathHeight GradedPathHeight.Profile ShiftedWords RearRead FrontRead FiveFortyTwo.Squared
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K}

/-- From either remaining true-height census, extract the same doubly
ended cover. Only the nonfeeder of a fifth-height pair is ever moved,
and the actual tableau, terminal weights, and all ten rows stay fixed. -/
theorem physical_frame (o : HasOrder 8 A b) (w : s+1≤10) (low : A.IsLowerTriangular)
    (g : K) (nz : g≠0) (hd : ∀ i,A i i=g) (short : ∀ i,¬Steps (edgeMatrix A g) b 8 i) :
    Nonempty (Frame A b g) := by
  classical
  let D:=forwardProfile short
  obtain ⟨r,loc,front,other,count⟩:=last_two_doubled_pairs o w low g nz hd short
  have one {h : ℕ} (bound : h<8) (not1 : h≠1) (notr : h≠r) : ∃ i,D.Alone h i:=by
    apply D.one_census
    rw [count h bound]
    simp only [occupants,ite_eq_right not1,ite_eq_right notr]
  have c1 : D.census 1=2:=by
    rw [count 1 (by decide)]
    rcases loc with rfl|rfl <;> decide
  have cr : D.census r=2:=by
    rw [count r (by omega)]
    rcases loc with rfl|rfl <;> decide
  obtain ⟨z,src⟩:=one (h:=0) (by decide) (by decide) (by omega)
  obtain ⟨a,sa⟩:=one (h:=2) (by decide) (by decide) (by omega)
  obtain ⟨b',sb⟩:=one (h:=3) (by decide) (by decide) (by omega)
  obtain ⟨c,sc⟩:=one (h:=4) (by decide) (by decide) (by omega)
  obtain ⟨t,st⟩:=one (h:=7) (by decide) (by decide) (by omega)
  obtain ⟨u,v,pair,dif⟩:=pair_from_split (D:=D) c1 front
  obtain ⟨i,j,otherPair,split⟩:=pair_from_split (D:=D) cr other
  have f:=third_clock_mean o w low g nz hd short src pair dif sa sb.1 sb.2.1
  rcases loc with rfl|rfl
  · obtain ⟨six,s6⟩:=one (h:=6) (by decide) (by decide) (by decide)
    have move {l k : Fin (s+1)} (P : D.PairAt 5 l k) (absent : edgeMatrix A g six l=0) :
        Nonempty (Frame A b g):=by
      have gap (x) (ax : D.active x) (tap : edgeMatrix A g x l≠0) : D.level x≠5+1:=
        fun h=>tap ((congrArg (fun h=>edgeMatrix A g h l) (s6.2.2 x ax h)).trans absent)
      let E:=D.raiseOne l 5 P.left.2 (by decide) gap
      exact ⟨⟨E,z,u,v,a,b',c,k,l,six,t,D.raised_lower (by decide) src,
        pair.raise_lower (by decide),dif,D.raised_lower (by decide) sa,
        D.raised_lower (by decide) sb,D.raised_lower (by decide) sc,
        D.raised_remaining P.ne.symm P.right.1 P.right.2 P.cover,
        P.raise_joins s6 (by decide) gap,st.raise_other (by decide) (by decide),f⟩⟩
    by_cases ei : edgeMatrix A g six i=0
    · exact move otherPair ei
    by_cases ej : edgeMatrix A g six j=0
    · exact move otherPair.flip ej
    have F:=fifth_feed_clock o w low nz hd st s6 otherPair.left.2 ei
    have G:=fifth_feed_clock o w low nz hd st s6 otherPair.right.2 ej
    exfalso
    apply split
    unfold rearShift at F G
    linear_combination G-F
  · obtain ⟨d,sd⟩:=one (h:=5) (by decide) (by decide) (by decide)
    exact ⟨⟨D,z,u,v,a,b',c,d,i,j,t,src,pair,dif,sa,sb,sc,sd,otherPair,st,f⟩⟩

end RKResearch.Certified.Graded.IntegralWord.Bilateral
