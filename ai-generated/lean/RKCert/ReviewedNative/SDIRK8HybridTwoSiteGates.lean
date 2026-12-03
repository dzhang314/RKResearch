module

public import RKCert.ReviewedNative.SDIRK8HybridProbeReads

@[expose] public section

/-! Any two genuinely supported input and output probes, whether seeded or
accelerated, share the original two central sites. The optional centered
clock uses the original forward abscissae, not an assumed dual tableau. -/
namespace RKResearch.Certified.Graded.DepthNine.Hybrid
open GradedPathHeight GradedPathHeight.Words GradedPathHeight.MiddlePencil ShiftedWords ShiftedProbes
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

def table (g t u : K) (e r : Bool→Leg K) (w : List (Letter K)) : Two K :=
  fun i j=>value g t u w (e j) (r i)

theorem supported_gates (F : Frame A b g) (o : HasOrder 8 A b) (e r : Bool→Leg K)
    (he : ∀j,(e j).cost≤3) (hr : ∀i,(r i).cost≤3)
    (ec : ∀j,F.cover.Col 4 (col A g F.t (e j))) (rc : ∀i,F.cover.Row 5 (rowLeg A b g F.u (r i))) :
    Gates (table g F.t F.u e r []) (table g F.t F.u e r [.mark 0]) (table g F.t F.u e r [.hop g]) := by
  let E:=fun j=>col A g F.t (e j)
  let R:=fun i=>rowLeg A b g F.u (r i)
  let N:=edgeMatrix A g
  have paid (w : List (Letter K)) (len : w.length≤1) (i j : Bool) :
      R i ⬝ᵥ run A w (E j)=table g F.t F.u e r w i j:=by
    apply actual_value o
    have h1:=hr i
    have h2:=he j
    omega
  have m : massRead R E=table g F.t F.u e r []:=by
    funext i j
    exact paid [] (by change 0≤1;decide) i j
  have k : clockRead (nodes A) R E=table g F.t F.u e r [.mark 0]:=by
    funext i j
    have m0:=paid [.mark 0] (by change 1≤1;decide) i j
    change R i ⬝ᵥ act A (.mark 0) (E j)=_ at m0
    rw [act_mark] at m0
    have eq : Words.diag (nodes A) 0 (E j)=(fun q=>nodes A q*E j q):=by
      funext q
      exact congrArg (fun z=>z*E j q) (sub_zero _)
    rw [eq] at m0
    exact m0
  have n : hopRead N R E=table g F.t F.u e r [.hop g]:=by
    funext i j
    have m0:=paid [.hop g] (by change 1≤1;decide) i j
    change R i ⬝ᵥ act A (.hop g) (E j)=_ at m0
    rw [act_hop,fw,pow_one] at m0
    exact m0
  rw [←m,←k,←n]
  exact on_two_levels F.cover (F.alone 4) (F.alone 5) (nodes A) R E rc ec

end RKResearch.Certified.Graded.DepthNine.Hybrid
