module
public import ERK12WidthEighteenCommonAllBegunLinearFull
public import ERKNativeCommonCentralEventGeometry
public import ERK12NativeRealFullSmallFlagSwitch
public import ERK12NativeAnchoredOneFreeSurjection
public import ERK12NativeFixedOneFreeOpeningExit
public import ERK12NativeFixedSmallFlagEndpoint

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}

/-- If all common heads are already open at the real central
linear input, the two genuine physical central transitions
are impossible. The previous event is either another residual
or the actual last common opening, with different exact tests. -/
theorem actual_real_common_zero_free_central_false
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b)
    {i o j p : Fin 18} (io : i≤o) (oj : o≤j) (jp : j≤p)
    (jump : o.val=i.val+1) (leap : p.val=j.val+1)
    {η : Fin 18 → ℝ} (late : LateAt p.val η)
    (line : zeroSpace A 6=sharpRawSextic A b ⊔ ℝ∙η)
    {r : ℕ} {w : Fin 18 → ℝ}
    (pure : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w r)
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    {g : Fin 18→ℝ} {α : ℝ} {Q q : ℝ[X]} (core : g∈sharpRawAnchoredBalanced A b)
    (rel : SharpDelayedNumerator A b g w η α Q) (qd : Q.natDegree≤r)
    (M J : Finset ℝ) (five : M.card=5) (sub : J⊆M)
    (model : ∀ a : ℝ,a∈M ↔ originalLobattoClockD a=0)
    (common : ∀ a : ℝ,a∈J ↔ originalLobattoClockD a=0 ∧ Q.eval a=0)
    (ds : originalLobattoPolynomial (K:=ℝ)=finiteClockFactors J*originalDeflatedD M J)
    (qs : Q=finiteClockFactors J*q) (ordinaryGuard : ∀ a∈M \ J,q.eval a≠0)
    {z : ℝ→ℝ} (ties : ActualCommonFirstTies (nodes A) (sharpRawAnchoredBalanced A b) J w z)
    (pivot : ∀ a∈J,q.eval a-a*(originalDeflatedD M J).eval a*z a≠0)
    (r1 : 1≤r) (debt : q.natDegree+J.card≤r) :
    let c := nodes A
    let U := sharpRawAnchoredBalanced A b
    let O := clockBlockEventSet c U (commonOpeningFeature J w)
    let B := clockBlockEventSet c U (commonResidualFeature J w z (sharpCoprimeNumeratorEventData Q w))
    (O i.val).card+(B i.val).card=r+2 →
    (O o.val).card+(B o.val).card=r+3 →
    (O j.val).card+(B j.val).card=r+3 →
    (O p.val).card+(B p.val).card=r+4 →
    O o.val=O j.val → B o.val=B j.val → O j.val=J → False := by
  dsimp only
  let c := nodes A
  let U := sharpRawAnchoredBalanced A b
  let v := commonOpeningFeature J w
  let residual := commonResidualFeature J w z (sharpCoprimeNumeratorEventData Q w)
  let O := clockBlockEventSet c U v
  let B := clockBlockEventSet c U residual
  let W := sharpCommonNumeratorWeight M J q z
  let Z (n : ℕ) := clockGridWeight W (B n)
  intro ni no nj np oPlateau bPlateau began
  change (O i.val).card+(B i.val).card=r+2 at ni
  change (O o.val).card+(B o.val).card=r+3 at no
  change (O j.val).card+(B j.val).card=r+3 at nj
  change (O p.val).card+(B p.val).card=r+4 at np
  change O o.val=O j.val at oPlateau
  change B o.val=B j.val at bPlateau
  change O j.val=J at began
  have off (a : ℝ) (am : a∈M) : a≠0 ∧ a≠1 := by
    have domain := real_fixed_lobatto_node_in_unit ((model a).mp am)
    exact ⟨ne_of_gt domain.1,ne_of_lt domain.2⟩
  have m0 (a : ℝ) (am : a∈M) : a≠0 := (off a am).1
  have root (a : ℝ) (am : a∈M) : originalLobattoClockD a=0 := (model a).mp am
  have subset (n : ℕ) : O n⊆J := fun _ h=>(mem_common_opening_event.mp h).1
  have done : O p.val=J := Finset.Subset.antisymm (subset _) (by
    rw [←began]
    exact clock_block_event_set_mono c U v jp)
  have grows : B (j.val+1)≠B j.val := by
    rw [←leap]
    intro same
    rw [same,done] at np
    rw [began] at nj
    omega
  obtain ⟨jFresh,jShape⟩ := clock_block_event_set_grows_by_exactly_one j grows
  change B (j.val+1)=insert (c j) (B j.val) at jShape
  rw [←leap] at jShape
  have Bcount : (B j.val).card+J.card=r+3 := by rw [began] at nj; omega
  obtain ⟨nz,⟨G⟩⟩ := actual_common_all_begun_linear_full_support strict ho f6 allRaw jp
    (by omega) late line pure head core rel qd M J five sub m0 root common ds qs ordinaryGuard
    ties pivot r1 debt began done jFresh jShape Bcount
  change ∀ a∈M,Z j.val a≠0 at nz
  change AnchoredDerivativeFamily M (c j) (Z j.val) 1 at G
  have older : O o.val=J := oPlateau.trans began
  have nondup := common_two_clock_events_no_double_jump ties (sharpCoprimeNumeratorEventData Q w) i
  have growth : (O i.val).card+(B i.val).card<(O (i.val+1)).card+(B (i.val+1)).card := by
    rw [←jump,ni,no]
    omega
  have kinds := two_clock_event_literal_step_cases (c:=c) (U:=U) (v:=v) (w:=residual) i nondup growth
  rcases kinds with ⟨opening,oshape,bStay⟩|⟨foreign,bshape,oStay⟩
  · change c i∉O i.val at opening
    change O (i.val+1)=insert (c i) (O i.val) at oshape
    change B (i.val+1)=B i.val at bStay
    rw [←jump] at oshape bStay
    have aO : c i∈O o.val := by rw [oshape]; exact Finset.mem_insert_self _ _
    have aJ := subset _ aO
    have oldOne : J \ O i.val={c i} := by
      ext x
      constructor
      · intro hx
        obtain ⟨xj,xno⟩ := Finset.mem_sdiff.mp hx
        rw [←older,oshape] at xj
        exact Finset.mem_singleton.mpr ((Finset.mem_insert.mp xj).resolve_right xno)
      · intro hx
        rw [Finset.mem_singleton.mp hx]
        exact Finset.mem_sdiff.mpr ⟨aJ,opening⟩
    have gain : J.card=(O i.val).card+1 := by rw [←older,oshape,Finset.card_insert_of_notMem opening]
    have bi : (B i.val).card+1+J.card=r+4 := by omega
    have bout : (B o.val).card+2+J.card=r+5 := by rw [bStay]; omega
    have sameIn : Z i.val=Z j.val := by dsimp only [Z]; rw [←bPlateau,bStay]
    have sameOut : Z o.val=Z j.val := by dsimp only [Z]; rw [bPlateau]
    have fwd (f P : ℝ[X]) (fd : f.natDegree≤5) (f0 : f.eval 0=0) (Pd : P.natDegree≤1)
        (val : ∀ x∈M,x≠c i→f.eval x=Z j.val x*P.eval x) :
        ∃ T : ℝ[X],T.natDegree≤2 ∧ ∀ x∈M,(primitive f).eval x=Z j.val x*T.eval x := by
      have before (x : ℝ) (xm : x∈M) (xf : x∉J \ O i.val) :
          f.eval x=Z i.val x*P.eval x := by
        rw [oldOne,Finset.mem_singleton] at xf
        rw [sameIn]
        exact val x xm xf
      obtain ⟨T,Td,after⟩ := actual_common_paid_scalar_transition strict ho f6 allRaw io
        (by omega) (late.mono (oj.trans jp)) line pure head core rel M J five sub m0 common ds qs
        ordinaryGuard ties pivot r1 debt f P fd f0 Pd bi bout before
      refine ⟨T,Td,fun x xm=>?_⟩
      have xNo : x∉J \ O o.val := by rw [older,Finset.sdiff_self]; exact Finset.notMem_empty _
      have val := after x xm xNo
      change (primitive f).eval x=Z o.val x*T.eval x at val
      rwa [sameOut] at val
    obtain ⟨f,P,fd,f0,Pd,val,reads⟩ := anchored_one_free_opening_pays_weight_preimage M five m0
      (sub aJ) (Z j.val) nz fwd
    exact fixed_one_free_opening_followed_by_small_flag_false M five root (sub aJ) nz G fd f0 Pd val reads
  · change c i∉B i.val at foreign
    change B (i.val+1)=insert (c i) (B i.val) at bshape
    change O (i.val+1)=O i.val at oStay
    rw [←jump] at bshape oStay
    have start : O i.val=J := oStay.symm.trans older
    have budget : (B i.val).card+2+J.card=r+4 := by rw [start] at ni; omega
    have evolve : Z j.val=fun x=>(x-c i)*Z i.val x := by
      dsimp only [Z]
      rw [←bPlateau,bshape,clock_grid_weight_insert W (B i.val) foreign]
    have nzStart (a : ℝ) (am : a∈M) : Z i.val a≠0 := by
      intro bad
      apply nz a am
      rw [evolve]
      change (a-c i)*Z i.val a=0
      rw [bad,mul_zero]
    have twoFlag := actual_common_all_begun_residual_flag strict ho f6 allRaw io
      (by omega) (late.mono (oj.trans jp)) line pure head core rel M J five sub m0 common ds qs
      ordinaryGuard ties pivot r1 debt start older foreign bshape budget
    obtain ⟨F⟩ := anchored_grid_forward_gives_derivative_family M five m0 (Z i.val) (c i) 2 M
      (fun _ h=>h) (by omega) nzStart twoFlag
    have aSeen : c i∈B j.val := by rw [←bPlateau,bshape]; exact Finset.mem_insert_self _ _
    have diff : c j≠c i := fun e=>jFresh (e.symm ▸ aSeen)
    rw [evolve] at G
    exact real_fixed_full_small_flag_switch_false five model diff nzStart F G

#print axioms actual_real_common_zero_free_central_false
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
