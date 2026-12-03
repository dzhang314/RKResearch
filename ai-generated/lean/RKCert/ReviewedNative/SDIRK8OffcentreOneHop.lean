module

public import RKCert.ReviewedNative.GradedPaidStrictHopEdges
public import RKCert.ReviewedNative.GradedShiftedPencilCommutator
public import RKCert.ReviewedNative.GradedShiftedPencilRight
public import RKCert.ReviewedNative.GradedPointLossSupport

@[expose] public section

/-! A lost highest diagonal of the two-site pairing puts both
one-hop ends on one side of a single site. The paid scalar
commutation identity then kills the remaining one-hop sandwich. -/
namespace RKResearch.Certified.Graded.DepthEight.Offcentre
open GradedPathHeight GradedPathHeight.Words ShiftedWords ShiftedProbes Accelerated
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {s H : ℕ} {A : Matrix (Fin s) (Fin s) K}
variable {b : Fin s→K} {g : K}

theorem front_same_cut (o : HasOrder 8 A b) (ng : g≠0)
    (D : Profile (edgeMatrix A g) b H) (t u : K) {k : ℕ}
    (h : D.Col k (fw (edgeMatrix A g) 1 (high A g t))) (r : D.Row k (low A b g u)) :
    trace g t u [.hop g]=0 := by
  have hop {j : ℕ} {v : Fin s→K} (h : D.Col j v) : D.Col (j+1) (act A (.hop g) v):=
    next_col h (p:=.hop g) rfl
  have vanish (w : List (Letter K)) (len : w.length≤2) {j : ℕ}
      (advance : D.Col j (run A w (fw (edgeMatrix A g) 1 (high A g t)))) (far : k<j) :
      trace g t u (.hop g::w)=0:=by
    rw [trace_first_hop o _ _ _ _ len]
    exact separate_dot D advance r far
  have two:=vanish [.hop g] (by change 1≤2;decide) (hop h) (by omega)
  have three:=vanish [.hop g,.hop g] (by change 2≤2;decide) (hop (hop h)) (by omega)
  have nc:=vanish [.mark 0,.hop g] (by change 2≤2;decide) (hop (ordinary_mark_keeps D h 0)) (by omega)
  have cn:=vanish [.hop g,.mark 0] (by change 2≤2;decide) (ordinary_mark_keeps D (hop h) 0) (by omega)
  have slide:=trace_slide_right g t u
  rw [nc,cn,three,two] at slide
  exact (mul_eq_zero.mp (show g^2*trace g t u [.hop g]=0 by
    simpa only [sub_self,mul_zero,zero_add] using slide.symm)).resolve_left (pow_ne_zero 2 ng)

theorem rear_same_cut (o : HasOrder 8 A b) (ng : g≠0)
    (D : Profile (edgeMatrix A g) b H) (t u : K) {k : ℕ}
    (h : D.Col k (high A g t)) (r : D.Row k (bw (edgeMatrix A g) 1 (low A b g u))) :
    trace g t u [.hop g]=0 := by
  have hop {j : ℕ} {v : Fin s→K} (h : D.Col j v) : D.Col (j+1) (act A (.hop g) v):=
    next_col h (p:=.hop g) rfl
  have vanish (w : List (Letter K)) (len : w.length≤2) {j : ℕ}
      (advance : D.Col j (run A w (high A g t))) (far : k<j) :
      trace g t u (w++[.hop g])=0:=by
    rw [trace_final_hop o _ _ _ _ len]
    exact separate_dot D advance r far
  have two:=vanish [.hop g] (by change 1≤2;decide) (hop h) (by omega)
  have three:=vanish [.hop g,.hop g] (by change 2≤2;decide) (hop (hop h)) (by omega)
  have nc:=vanish [.hop g,.mark 0] (by change 2≤2;decide) (ordinary_mark_keeps D (hop h) 0) (by omega)
  have cn:=vanish [.mark 0,.hop g] (by change 2≤2;decide) (hop (ordinary_mark_keeps D h 0)) (by omega)
  have slide:=trace_slide g t u
  change trace g t u [.hop g,.hop g]=0 at two
  change trace g t u [.hop g,.hop g,.hop g]=0 at three
  change trace g t u [.hop g,.mark 0,.hop g]=0 at nc
  change trace g t u [.mark 0,.hop g,.hop g]=0 at cn
  rw [nc,cn,three,two] at slide
  exact (mul_eq_zero.mp (show g^2*trace g t u [.hop g]=0 by
    simpa only [sub_self,mul_zero,zero_add] using slide.symm)).resolve_left (pow_ne_zero 2 ng)

end RKResearch.Certified.Graded.DepthEight.Offcentre
