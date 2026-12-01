module

public import RKCert.ReviewedNative.SDIRK8SixLevelFiltration

@[expose] public section

namespace RKResearch.Certified.Graded.SDIRKEightDepth
open RKResearch SDIRKSix
open scoped Matrix
variable {K : Type*} [Field K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K} {g : K}

theorem eval_hp_add (u v : ℕ) (x : Fin s → K) :
    Op.eval A (hp g (u+v)) x = Op.eval A (hp g u) (Op.eval A (hp g v) x) := by
  induction u with
  | zero => simp [hp, Op.eval]
  | succ u ih =>
    rw [Nat.succ_add]
    change Op.eval A (hop g) (Op.eval A (hp g (u+v)) x) = _
    rw [ih]
    rfl

namespace LevelCover
variable (D : LevelCover A b g)

/-- A six-hop word marks exactly one physical level. Constancy on the level is
sufficient even when several individual nonzero paths cancel. -/
theorem single_eq (r : ℕ) (hr : r≤6) (c : K)
    (hc : ∀ i, D.active i → D.level i=r → nodes A i=c) :
    row b (Op.eval A (single g r) 1) = c*row b (Op.eval A (hp g 6) 1) := by
  let x := Op.eval A (hp g r) (1 : Fin s → K)
  have h : D.filt r x := by simpa [x] using D.hp_raises r (D.bottom 1)
  have hh : D.filt (r+1) (diag (nodes A) x-c • x) := by
    intro i hi hi2
    change nodes A i*x i - c*x i = 0
    by_cases v : D.level i<r
    · rw [h i hi v]
      ring
    · rw [hc i hi (by omega), sub_self]
  have ht := D.hp_raises (6-r) hh
  rw [show r+1+(6-r)=7 by omega] at ht
  have out := D.row_zero ht
  rw [map_sub, map_smul, map_sub, map_smul, smul_eq_mul] at out
  have eq : Op.eval A (hp g (6-r)) x = Op.eval A (hp g 6) 1 := by
    dsimp only [x]
    rw [← eval_hp_add, show 6-r+r=6 by omega]
  rw [eq] at out
  exact sub_eq_zero.mp out

end LevelCover
end RKResearch.Certified.Graded.SDIRKEightDepth
