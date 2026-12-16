module

public import RKCert.ReviewedNative.Chronological.AnchoredSupportedQuotientGrowth
public import RKCert.ReviewedNative.Chronological.AnchoredTerminalBlockGrowth
import Lean.Elab.Tactic.Omega

public section

/-! # The actual supported mixed interval degree contradiction -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module

variable {K : Type*} [Field K]

/-- Positive growth of a literal clock read detects a proper clock
and has exactly the growth of the corresponding coordinate. -/
theorem rational_clock_growth_live {u : RatFunc K} {a : K} {d : ℤ} (d₀ : 0≤d)
    (growth : d<(a • u).intDegree) : a≠0 ∧ u≠0 ∧ d<u.intDegree := by
  have a₀ : a≠0 := by
    intro no
    rw [no,zero_smul,RatFunc.intDegree_zero] at growth
    omega
  have u₀ : u≠0 := by
    intro no
    rw [no,smul_zero,RatFunc.intDegree_zero] at growth
    omega
  have c₀ : RatFunc.C a≠0 := fun eq => a₀ (RatFunc.C_injective (eq.trans (map_zero _).symm))
  rw [RatFunc.smul_eq_C_mul,RatFunc.intDegree_mul c₀ u₀,RatFunc.intDegree_C,zero_add] at growth
  exact ⟨a₀,u₀,growth⟩

set_option maxHeartbeats 2400000

/-- A full supported central block and a second supported interval
(with either block full) cannot both fit under the proper-clock
quadratic cap. The earlier gains are read on the literal smaller
prefix of the same terminal column, not on a second fold. The entry edge
between the two plateau intervals is retained in the second head. -/
theorem physicalPrefix_supported_mixed_clock_contradiction
    {n a b p c : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix (Fin n) (Fin n) K) (tri : ∀ i j, i.val<j.val → M i j=0)
    (clk : Fin n → K) (W : Submodule K (Fin n → K)) (ab : a≤b) (bp : b≤p) (pc : p≤c)
    (a₀ : 0<a)
    (detectAB : Disjoint (prefixErrors W b) (physicalPrefixRestriction ab).ker)
    (detectBC : Disjoint (prefixErrors W c) (physicalPrefixRestriction (bp.trans pc)).ker)
    (detectPC : Disjoint (prefixErrors W c) (physicalPrefixRestriction pc).ker)
    (supportB : ∀ w∈(prefixPrimitive M W b).ker, w ∘ physicalPrefixInclusion ab=0)
    (supportC : ∀ w∈(prefixPrimitive M W c).ker, w ∘ physicalPrefixInclusion pc=0)
    (L : ((PhysicalPrefix n c → K) ⧸ prefixErrors W c) ≃ₗ[K] (κ → K))
    (z : PhysicalPrefix n c → RatFunc K) :
    let J := PhysicalInterval n a b
    let J' := PhysicalInterval n p c
    let y := fun i : J => clk i.val
    let y' := fun i : J' => clk i.val
    let B := M.submatrix (Subtype.val : J → Fin n) Subtype.val
    let B' := M.submatrix (Subtype.val : J' → Fin n) Subtype.val
    let D := (L.toLinearMap.comp (prefixPrimitive M W c)).toMatrix'
    let T := (L.toLinearMap.comp (prefixClock clk W c)).toMatrix'
    (B.mulVecLin.ker=LinearMap.range B.mulVecLin ∧ ∀ v, B.mulVecLin (y*v)=y*B.mulVecLin v) ∨
      (B'.mulVecLin.ker=LinearMap.range B'.mulVecLin ∧ ∀ v, B'.mulVecLin (y'*v)=y'*B'.mulVecLin v) →
    z∈rationalPencilKernel T D 0 →
    (∀ i : PhysicalPrefix n a, (z (physicalPrefixInclusion (ab.trans (bp.trans pc)) i)).intDegree≤0) →
    (∃ i : PhysicalPrefix n a, z (physicalPrefixInclusion (ab.trans (bp.trans pc)) i)≠0 ∧
      (z (physicalPrefixInclusion (ab.trans (bp.trans pc)) i)).intDegree=0) →
    (∀ i, clk i.val≠0 → (z i).intDegree≤2) → False := by
  classical
  intro J J' y y' B B' D T full pen regular normalize cap
  let I := PhysicalPrefix n b
  let h := physicalPrefixInclusion (n := n) (bp.trans pc)
  let pR := z ∘ physicalPrefixInclusion pc
  let p₀ : 0<p := a₀.trans_le (ab.trans bp)
  let k := physicalPrefixInclusion (n := n) bp
  let bR := z ∘ h
  let f := physicalIntervalInclusion (n := n) (c := b) a₀
  let f' := physicalIntervalInclusion (n := n) (c := c) p₀
  let Lb := (Module.finBasis K ((I → K) ⧸ prefixErrors W b)).equivFun
  obtain ⟨E,_,exactOn,_⟩ := exists_physicalPrefix_error_lift W (bp.trans pc) detectBC
  have head := (physicalPrefix_rational_block_equation M tri clk W (bp.trans pc) (a₀.trans_le ab) L Lb E exactOn z pen).1
  have peak : ∃ i : PhysicalPrefix n a, bR (physicalPrefixInclusion ab i)≠0 ∧
      (bR (physicalPrefixInclusion ab i)).intDegree=0 := normalize
  have base (i : PhysicalPrefix n a) : (bR (physicalPrefixInclusion ab i)).intDegree≤0 := regular i
  have advance (q : ℤ) (q₁ : 1≤q) (e : q=1 → B'.mulVecLin.ker=LinearMap.range B'.mulVecLin ∧
      ∀ v, B'.mulVecLin (y'*v)=y'*B'.mulVecLin v)
      (has : ∃ i : I, bR i≠0 ∧ q≤(bR i).intDegree) : False := by
    obtain ⟨i,i₀,di⟩ := has
    obtain ⟨k_1,_,top⟩ := Finset.exists_max_image Finset.univ
      (fun j : PhysicalPrefix n p => (pR j).intDegree) ⟨k i,Finset.mem_univ (k i)⟩
    let d := (pR k_1).intDegree
    have ds : q≤d := di.trans (top (k i) (Finset.mem_univ (k i)))
    have d₀ : 0≤d := by omega
    have k₀ : pR k_1≠0 := by
      intro z
      change q≤(pR k_1).intDegree at ds
      rw [z,RatFunc.intDegree_zero] at ds
      omega
    have bTop : ∀ i : PhysicalPrefix n p, (z (physicalPrefixInclusion pc i)).intDegree≤d := fun i => top i (Finset.mem_univ i)
    have peak : ∃ i : PhysicalPrefix n p, z (physicalPrefixInclusion pc i)≠0 ∧ (z (physicalPrefixInclusion pc i)).intDegree=d :=
      ⟨k_1,k₀,rfl⟩
    by_cases hq : q=1
    · obtain ⟨col,comm⟩ := e hq
      obtain ⟨j,hj⟩ := physicalPrefix_full_block_clock_growth M tri clk W pc p₀ L detectPC supportC z
        col comm pen d d₀ bTop peak
      have h0 : 0≤d+1 := by omega
      obtain ⟨xp,_,high⟩ := rational_clock_growth_live h0 hj
      have ub := cap (f' j) xp
      rw [hq] at ds
      change d+1<(z (f' j)).intDegree at high
      omega
    · obtain ⟨j,_,hj⟩ := physicalPrefix_supported_block_clock_growth M tri clk W pc p₀ L detectPC supportC z
        pen d (fun i => Or.inr (bTop i)) peak
      obtain ⟨xp,_,high⟩ := rational_clock_growth_live d₀ hj
      have ub := cap (f' j) xp
      change d<(z (f' j)).intDegree at high
      omega
  rcases full with ⟨col,comm⟩ | ⟨col,comm⟩
  · obtain ⟨j,hj⟩ := physicalPrefix_full_block_clock_growth M tri clk W ab a₀ Lb detectAB supportB bR
      col comm head 0 le_rfl base peak
    have jx := rational_clock_growth_live (by decide : (0:ℤ)≤0+1) hj
    exact advance 2 (by decide) (fun no => (by decide : (2:ℤ)≠1) no |>.elim)
      ⟨f j,jx.2.1,by have e := jx.2.2; change _<(bR (f j)).intDegree at e; omega⟩
  · obtain ⟨j,_,hj⟩ := physicalPrefix_supported_block_clock_growth M tri clk W ab a₀ Lb detectAB supportB bR
      head 0 (fun i => Or.inr (base i)) peak
    have jx := rational_clock_growth_live (by decide : (0:ℤ)≤0) hj
    exact advance 1 le_rfl (fun _ => ⟨col,comm⟩) ⟨f j,jx.2.1,by have e := jx.2.2; change _<(bR (f j)).intDegree at e; omega⟩

end RKResearch.Certified.Graded.Chronological
