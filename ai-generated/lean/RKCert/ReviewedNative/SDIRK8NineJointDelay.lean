module

public import RKCert.ReviewedNative.SDIRK8NineFiveStageWindows
public import RKCert.ReviewedNative.GradedShiftedPencilCommutator
public import RKCert.ReviewedNative.GradedPointLossSupport
public import RKCert.ReviewedNative.GradedRowSingletonPower

@[expose] public section

/-! On a full chain the genuine one-hop cross read cannot both be
zero by the scalar commutation test and nonzero from the two neighboring
leading physical head entries. All output weights remain original. -/
namespace RKResearch.Certified.Graded.DepthNine.Frame
open GradedPathHeight GradedPathHeight.Words ShiftedWords ShiftedProbes
open DepthEight.Accelerated
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem delayed_ends_live (F : Frame A b g) (o : HasOrder 8 A b) (ng : g≠0) (t u : K) :
    (F.cover.Col 4 (high A g t) → high A g t (F.spine.node 4)≠0) ∧
    (F.cover.Row 5 (low A b g u) → low A b g u (F.spine.node 5)≠0) :=
  ⟨fun h lost=>F.fronts_on_five o ng t
     (F.cover.col_without_site (F.alone 4) h lost),
   fun h lost=>F.rears_on_five o ng u
     (F.cover.row_without_site (k:=4) (F.alone 5) h lost)⟩

theorem joint_short_read (F : Frame A b g) (o : HasOrder 8 A b) (ng : g≠0) (t u : K)
    (f : F.cover.Col 4 (high A g t)) (r : F.cover.Row 5 (low A b g u)) :
    trace g t u [.hop g]≠0 := by
  have step : F.cover.Col 5 (act A (.hop g) (high A g t)):=next_col f (p:=.hop g) rfl
  have live:=F.delayed_ends_live o ng t u
  rw [←trace_true o _ _ _ _ (by change 1≤3;decide)]
  change low A b g u ⬝ᵥ act A (.hop g) (high A g t)≠0
  rw [F.cover.singleton_dot (F.alone 5) r step,act_hop]
  apply mul_ne_zero (live.2 r)
  exact F.cover.col_step (F.alone 4) (F.alone 5) f (live.1 f) (F.spine.edge 4)

theorem joint_zero_short_read (F : Frame A b g) (o : HasOrder 8 A b) (ng : g≠0) (t u : K)
    (f : F.cover.Col 4 (high A g t)) (r : F.cover.Row 5 (low A b g u)) :
    trace g t u [.hop g]=0 := by
  have hop {k : ℕ} {z : Fin s→K} (h : F.cover.Col k z) :
      F.cover.Col (k+1) (act A (.hop g) z):=next_col h (p:=.hop g) rfl
  have vanish {k : ℕ} (w : List (Letter K)) (pay : w.length≤3)
      (h : F.cover.Col k (run A w (high A g t))) (sep : 5<k) : trace g t u w=0:=by
    rw [←trace_true o _ _ _ _ pay]
    exact separate_dot F.cover h r sep
  have two:=vanish [.hop g,.hop g] (by change 2≤3;decide) (hop (hop f)) (by decide)
  have three:=vanish [.hop g,.hop g,.hop g] (by change 3≤3;decide) (hop (hop (hop f))) (by decide)
  have nc:=vanish [.hop g,.mark 0,.hop g] (by change 3≤3;decide)
    (hop (ordinary_mark_keeps F.cover (hop f) 0)) (by decide)
  have cn:=vanish [.mark 0,.hop g,.hop g] (by change 3≤3;decide)
    (hop (hop (ordinary_mark_keeps F.cover f 0))) (by decide)
  have slide:=trace_slide g t u
  rw [nc,cn,three,two] at slide
  have prod : g^2*trace g t u [.hop g]=0:=by simpa only [sub_self,mul_zero,zero_add] using slide.symm
  exact (mul_eq_zero.mp prod).resolve_left (pow_ne_zero 2 ng)

theorem no_joint_delay (F : Frame A b g) (o : HasOrder 8 A b) (ng : g≠0) (t u : K) :
    ¬(F.cover.Col 4 (high A g t) ∧ F.cover.Row 5 (low A b g u)) :=
  fun ⟨f,r⟩=>F.joint_short_read o ng t u f r (F.joint_zero_short_read o ng t u f r)

end RKResearch.Certified.Graded.DepthNine.Frame
