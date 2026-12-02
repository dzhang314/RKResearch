module

public import ERK12WidthEighteenMinimumRankThreeQuartic

@[expose] public section

/-! # The paid quadratic, cubic and quartic positions of a measured head -/
namespace RKResearch.Certified.Graded
open RKResearch Module RKCert.OneEscape
open scoped Matrix

section Chain
variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable {T : V→ₗ[K]V} {U : Submodule K V} {w : V}

/-- If a later clock iterate is independent of all its predecessors
modulo a stable core, every positive earlier leading iterate is too. -/
theorem clock_chain_earlier_iterate_unpaid
    (stable : U.map T≤U) {m n : ℕ} (pos : 0<m) (mn : m≤n)
    (late : (T^n) w∉chain T U w n) : (T^m) w∉chain T U w m := by
  intro h
  let B := chain T U w m
  have now : chain T U w (m+1)=B := by
    change B⊔K∙((T^m) w)=B
    exact sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr h)
  have inv : B.map T≤B := by
    calc
      B.map T≤B⊔B.map T := le_sup_right
      _=chain T U w (m+1) := clock_chain_next stable pos
      _=B := now
  have start : w∈B := by
    have e := ((clock_chain_le_iff (T:=T) (U:=U) (w:=w) m).mp le_rfl).2 0 pos
    simpa only [pow_zero,Module.End.one_apply] using e
  have powers (j : ℕ) : (T^j) w∈B := by
    induction j with
    | zero => simpa only [pow_zero,Module.End.one_apply] using start
    | succ j ih =>
      rw [pow_succ',Module.End.mul_eq_comp,LinearMap.comp_apply]
      exact inv (Submodule.mem_map_of_mem ih)
  have through : B≤chain T U w n := by
    have a := (clock_chain_le_iff (T:=T) (U:=U) (w:=w) n).mp le_rfl
    exact (clock_chain_le_iff m).mpr ⟨a.1,fun k hk=>a.2 k (hk.trans_le mn)⟩
  exact late (through (powers n))

end Chain

namespace ERK12.WidthEighteen
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- Three true clock peels lower the available head degree through
the actual quartic, cubic and quadratic rooted grades. No premise on
the raw mask, numerical clock values, or quartic rank is used. -/
theorem actual_minimum_head_low_grade_peels
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) {r : ℕ} (r3 : 3≤r)
    {U : Submodule K (Fin 18→K)} {w : Fin 18→K} (H : MinimumLiveHead A r U w) :
    zeroSpace A 4≤chain (diag (nodes A)) U w (r-1) ∧
    zeroSpace A 3≤chain (diag (nodes A)) U w (r-2) ∧
    zeroSpace A 2≤chain (diag (nodes A)) U w (r-3) := by
  let Y := diag (nodes A)
  have late : (Y^r) w∉chain Y U w r := actual_minimum_head_next_unpaid strict ho f6 H
  have unpaid {n : ℕ} (np : 0<n) (nr : n≤r) :
      (Y^n) w∉chain Y U w n := clock_chain_earlier_iterate_unpaid H.stable np nr late
  have peel {j n : ℕ} (band : zeroSpace A (j+1)≤chain Y U w (n+1))
      (top : (Y^(n+1)) w∉chain Y U w (n+1)) :
      zeroSpace A j≤chain Y U w n := by
    intro v hv
    exact clock_chain_drop_of_next_unpaid H.stable n top
      (band (zeroSpace_mono A (Nat.le_succ j) hv)) (band (diag_zeroSpace A j hv))
  have eq4 : r-1+1=r := by omega
  have eq3 : r-2+1=r-1 := by omega
  have eq2 : r-3+1=r-2 := by omega
  have fourth : zeroSpace A 4≤chain Y U w (r-1) :=
    peel (j:=4) (n:=r-1) (by rw [eq4,←H.five])
      (unpaid (by omega) (by omega))
  have third : zeroSpace A 3≤chain Y U w (r-2) :=
    peel (j:=3) (n:=r-2) (by simpa only [eq3] using fourth)
      (unpaid (by omega) (by omega))
  have second : zeroSpace A 2≤chain Y U w (r-3) :=
    peel (j:=2) (n:=r-3) (by simpa only [eq2] using third)
      (unpaid (by omega) (by omega))
  exact ⟨fourth,third,second⟩

#print axioms clock_chain_earlier_iterate_unpaid
#print axioms actual_minimum_head_low_grade_peels

end ERK12.WidthEighteen
end RKResearch.Certified.Graded
