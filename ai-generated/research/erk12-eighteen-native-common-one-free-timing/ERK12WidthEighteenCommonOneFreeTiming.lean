module
public import ERK12WidthEighteenCommonOneFreeSmallResidualFalse
public import ERKNativeCommonCentralEventGeometry
public import ERKNativeTwoCommonOpeningSets

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- If exactly one physical common head is still free at the
central input, both neighboring measured events must be actual
common openings. A residual on the left pays the impossible
affine one-free shift, and on the right the impossible constant
one-free shift. The exact two unseen clocks and shared hull are
returned without assuming any later scalar inverse rule. -/
theorem actual_common_one_free_forces_two_openings
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b)
    {i o j p : Fin 18} (io : i≤o) (oj : o≤j) (jp : j≤p)
    (jump : o.val=i.val+1) (leap : p.val=j.val+1)
    {η : Fin 18 → K} (late : LateAt p.val η)
    (line : zeroSpace A 6=sharpRawSextic A b ⊔ K∙η)
    {r : ℕ} {w : Fin 18 → K}
    (pure : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w r)
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    {g : Fin 18→K} {α : K} {Q q : K[X]} (core : g∈sharpRawAnchoredBalanced A b)
    (rel : SharpDelayedNumerator A b g w η α Q) (qd : Q.natDegree≤r)
    (M J : Finset K) (five : M.card=5) (sub : J⊆M) (m0 : ∀ a∈M,a≠0)
    (model : ∀ a∈M,originalLobattoClockD a=0)
    (common : ∀ a : K,a∈J ↔ originalLobattoClockD a=0 ∧ Q.eval a=0)
    (ds : originalLobattoPolynomial (K:=K)=finiteClockFactors J*originalDeflatedD M J)
    (qs : Q=finiteClockFactors J*q) (ordinaryGuard : ∀ a∈M \ J,q.eval a≠0)
    {z : K→K} (ties : ActualCommonFirstTies (nodes A) (sharpRawAnchoredBalanced A b) J w z)
    (pivot : ∀ a∈J,q.eval a-a*(originalDeflatedD M J).eval a*z a≠0)
    (r1 : 1≤r) (debt : q.natDegree+J.card≤r) {γ : K} :
    let c := nodes A
    let U := sharpRawAnchoredBalanced A b
    let O := clockBlockEventSet c U (commonOpeningFeature J w)
    let B := clockBlockEventSet c U (commonResidualFeature J w z (sharpCoprimeNumeratorEventData Q w))
    (O i.val).card+(B i.val).card=r+2 →
    (O o.val).card+(B o.val).card=r+3 →
    (O j.val).card+(B j.val).card=r+3 →
    (O p.val).card+(B p.val).card=r+4 →
    O o.val=O j.val → B o.val=B j.val → J \ O j.val={γ} →
      c j=γ ∧ c i≠γ ∧ c i∈J ∧ γ∈J ∧ J \ O i.val={c i,γ} ∧
        J \ O p.val=∅ ∧ B i.val=B o.val ∧ B j.val=B p.val := by
  dsimp only
  let c := nodes A
  let U := sharpRawAnchoredBalanced A b
  let v := commonOpeningFeature J w
  let residual := commonResidualFeature J w z (sharpCoprimeNumeratorEventData Q w)
  let O := clockBlockEventSet c U v
  let B := clockBlockEventSet c U residual
  intro ni no nj np op bp one
  change (O i.val).card+(B i.val).card=r+2 at ni
  change (O o.val).card+(B o.val).card=r+3 at no
  change (O j.val).card+(B j.val).card=r+3 at nj
  change (O p.val).card+(B p.val).card=r+4 at np
  change O o.val=O j.val at op
  change B o.val=B j.val at bp
  change J \ O j.val={γ} at one
  have subO (n : ℕ) : O n⊆J := fun _ h=>(mem_common_opening_event.mp h).1
  have oneAtO : J \ O o.val={γ} :=
    (congrArg (fun S : Finset K=>J \ S) op).trans one
  have diffJ : J.card=(O j.val).card+1 := by
    have size := Finset.card_sdiff_of_subset (subO j.val)
    have le := Finset.card_le_card (subO j.val)
    rw [one,Finset.card_singleton] at size
    omega
  have forbidden (u t : Fin 18) (ut : u≤t) (tp : t≤p) (st : t.val ≤ u.val+1)
      (s : ℕ) (small : s≤1) (fu : J \ O u.val={γ}) (ft : J \ O t.val={γ})
      (fresh : c u∉B u.val) (eq : B t.val=insert (c u) (B u.val))
      (counter : (B u.val).card+s+J.card=r+4) : False :=
    actual_common_one_free_small_residual_false strict ho f6 allRaw ut st (late.mono tp) line
      pure head core rel qd M J five sub m0 model common ds qs ordinaryGuard ties pivot r1 debt
      small fu ft fresh eq counter
  have twoGrow : (O j.val).card+(B j.val).card<(O (j.val+1)).card+(B (j.val+1)).card := by
    rw [←leap,nj,np]; omega
  have next := two_clock_event_literal_step_cases (c:=c) (U:=U) (v:=v) (w:=residual) j
    (common_two_clock_events_no_double_jump ties (sharpCoprimeNumeratorEventData Q w) j) twoGrow
  have nextOpen : c j∉O j.val ∧ O p.val=insert (c j) (O j.val) ∧ B p.val=B j.val := by
    rw [←leap] at next
    rcases next with opens|⟨fresh,shape,stay⟩
    · exact opens
    change O p.val=O j.val at stay
    have stays : J \ O p.val={γ} := (congrArg (fun S : Finset K=>J \ S) stay).trans one
    have budget : (B j.val).card+0+J.card=r+4 := by omega
    exact (forbidden j p jp le_rfl (by omega) 0 (by decide) one stays fresh shape budget).elim
  obtain ⟨jFresh,jOpen,jRemain⟩ := nextOpen
  have oneGrow : (O i.val).card+(B i.val).card<(O (i.val+1)).card+(B (i.val+1)).card := by
    rw [←jump,ni,no]; omega
  have prev := two_clock_event_literal_step_cases (c:=c) (U:=U) (v:=v) (w:=residual) i
    (common_two_clock_events_no_double_jump ties (sharpCoprimeNumeratorEventData Q w) i) oneGrow
  have prevOpen : c i∉O i.val ∧ O o.val=insert (c i) (O i.val) ∧ B o.val=B i.val := by
    rw [←jump] at prev
    rcases prev with ops|⟨fresh,shape,stay⟩
    · exact ops
    change O o.val=O i.val at stay
    have survives : J \ O i.val={γ} := by rw [←stay,oneAtO]
    have size : J.card=(O i.val).card+1 := by rw [←stay,op]; exact diffJ
    have bud : (B i.val).card+1+J.card=r+4 := by omega
    exact (forbidden i o io (oj.trans jp) (by omega) 1 (by decide) survives oneAtO fresh shape bud).elim
  obtain ⟨aFresh,aOp,aRemain⟩ := prevOpen
  have nowStep : O p.val=insert (c j) (O o.val) := jOpen.trans
    (congrArg (fun s : Finset K=>insert (c j) s) op.symm)
  have jOld : c j∉O o.val := fun hx=>jFresh (op ▸ hx)
  obtain ⟨jγ,different,aJ,γJ,pair,none⟩ :=
    two_literal_common_openings_free_sets J (O i.val) (O o.val) (O p.val) (subO o.val) (subO p.val)
      aFresh jOld aOp nowStep oneAtO
  exact ⟨jγ,different,aJ,γJ,pair,none,aRemain.symm,jRemain.symm⟩

#print axioms actual_common_one_free_forces_two_openings
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
