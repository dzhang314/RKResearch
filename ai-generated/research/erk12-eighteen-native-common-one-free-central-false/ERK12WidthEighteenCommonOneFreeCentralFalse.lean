module
public import ERK12WidthEighteenCommonOneFreeTiming
public import ERK12NativeCommonConsecutivePaidOpeningsExit

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- The actual one-free central case now forces and pays the
two consecutive common openings, with exactly the same hull
and weights. Their exact fixed inverse-primitive obstruction
closes the genuine original chronology. -/
theorem actual_common_one_free_central_false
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
      False := by
  dsimp only
  let c := nodes A
  let U := sharpRawAnchoredBalanced A b
  let O := clockBlockEventSet c U (commonOpeningFeature J w)
  let B := clockBlockEventSet c U (commonResidualFeature J w z (sharpCoprimeNumeratorEventData Q w))
  let W := sharpCommonNumeratorWeight M J q z
  let Z := clockGridWeight W (B j.val)
  intro ni no nj np op bp one
  change (O j.val).card+(B j.val).card=r+3 at nj
  change O o.val=O j.val at op
  change B o.val=B j.val at bp
  change J \ O j.val={γ} at one
  obtain ⟨jγ,apart,αJ,γJ,pair,none,iB,pB⟩ := actual_common_one_free_forces_two_openings
    strict ho f6 allRaw io oj jp jump leap late line pure head core rel qd M J five sub m0 model
    common ds qs ordinaryGuard ties pivot r1 debt ni no nj np op bp one
  change J \ O i.val={c i,γ} at pair
  change J \ O p.val=∅ at none
  change B i.val=B o.val at iB
  change B j.val=B p.val at pB
  have iEq : B i.val=B j.val := iB.trans bp
  have oFree : J \ O o.val={γ} := by rw [op,one]
  have originalFree : γ∈J \ O j.val := by rw [one]; exact Finset.mem_singleton_self _
  have clear : blockMatch c w U γ j.val := not_not.mp (fun h=>
    (Finset.mem_sdiff.mp originalFree).2 (mem_common_opening_event.mpr ⟨γJ,h⟩))
  have outside := actual_common_free_residual_events_are_foreign strict ho f6 allRaw (late.mono jp)
    line pure head core rel qd J common ties γJ clear
  have full (x : K) (xm : x∈M) : Z x≠0 := by
    have b0 : W x≠0 := sharp_common_base_weight_ne_zero M J q z xm (m0 x xm) ordinaryGuard pivot
    exact (clock_grid_weight_ne_iff (B j.val) b0).mpr (fun hit=>outside x hit (model x xm))
  have subO : O j.val⊆J := fun _ h=>(mem_common_opening_event.mp h).1
  have os := Finset.card_sdiff_of_subset subO
  rw [one,Finset.card_singleton] at os
  have jSize : (B j.val).card+0+J.card=r+4 := by
    have cap := Finset.card_le_card subO
    omega
  have iSize : (B i.val).card+0+J.card=r+4 := by rwa [iEq]
  have oSize : (B o.val).card+1+J.card=r+5 := by rw [bp]; omega
  have pSize : (B p.val).card+1+J.card=r+5 := by rw [←pB]; omega
  apply fixed_two_consecutive_paid_openings_false M five model m0 (sub γJ) (sub αJ) apart Z full
  · intro f P fd f0 Pd reads
    have allowed (x : K) (xm : x∈M) (off : x∉J \ O i.val) :
        f.eval x=clockGridWeight W (B i.val) x*P.eval x := by
      rw [iEq]
      have notα : x≠c i := fun e=>off (by rw [pair,e]; exact Finset.mem_insert_self _ _)
      have notγ : x≠γ := fun e=>off (by rw [pair,e]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      exact reads x xm notγ notα
    obtain ⟨T,Td,seen⟩ := actual_common_paid_scalar_transition strict ho f6 allRaw io
      (by omega) (late.mono (oj.trans jp)) line pure head core rel M J five sub m0 common ds qs
      ordinaryGuard ties pivot r1 debt f P fd f0 Pd iSize oSize allowed
    refine ⟨T,Td,fun x xm xγ=>?_⟩
    have noFree : x∉J \ O o.val := by rw [oFree,Finset.mem_singleton]; exact xγ
    have ans := seen x xm noFree
    change (primitive f).eval x=clockGridWeight W (B o.val) x*T.eval x at ans
    rwa [bp] at ans
  · intro f P fd f0 Pd reads
    have allowed (x : K) (xm : x∈M) (off : x∉J \ O j.val) :
        f.eval x=Z x*P.eval x := by
      rw [one,Finset.mem_singleton] at off
      exact reads x xm off
    obtain ⟨T,Td,seen⟩ := actual_common_paid_scalar_transition strict ho f6 allRaw jp
      (by omega) late line pure head core rel M J five sub m0 common ds qs
      ordinaryGuard ties pivot r1 debt f P fd f0 Pd jSize pSize allowed
    refine ⟨T,Td,fun x xm=>?_⟩
    have noFree : x∉J \ O p.val := by rw [none]; exact Finset.notMem_empty _
    have ans := seen x xm noFree
    change (primitive f).eval x=clockGridWeight W (B p.val) x*T.eval x at ans
    rwa [←pB] at ans

#print axioms actual_common_one_free_central_false
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
