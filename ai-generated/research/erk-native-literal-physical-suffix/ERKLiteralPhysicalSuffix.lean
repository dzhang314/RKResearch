module

public import ERKLiteralOneTerminalCopy
public import ERKNativePhysicalZeroColumnCut
public import ERKDeadColumnAlignment

@[expose] public section

/-! # Exact last-position transposes and deletion of one unused physical column -/
namespace RKResearch.Certified.Graded.Reverse
open RKResearch FiniteRootedTree
open scoped Matrix FiniteRootedTree

section Suffix
variable {R : Type*} [CommRing R] {n : ℕ}

/-- Strictness kills the final physical column. -/
theorem strict_transpose_at_last {B : Matrix (Fin (n+1)) (Fin (n+1)) R}
    (st : ∀ i j,i≤j → B i j=0) (v : Fin (n+1)→R) :
    mat B.transpose v (Fin.last n)=0 := by
  change (∑ j : Fin (n+1),B j (Fin.last n)*v j)=0
  exact Finset.sum_eq_zero fun j _=>by rw [st _ _ (Fin.le_last j),zero_mul]

/-- The penultimate retained column has exactly one possible receiver. -/
theorem strict_transpose_at_second_last {B : Matrix (Fin (n+2)) (Fin (n+2)) R}
    (st : ∀ i j,i≤j → B i j=0) (v : Fin (n+2)→R) :
    mat B.transpose v (Fin.last n).castSucc=
      B (Fin.last (n+1)) (Fin.last n).castSucc*v (Fin.last (n+1)) := by
  let p : Fin (n+2) := (Fin.last n).castSucc
  change (∑ j : Fin (n+2),B j p*v j)=_
  rw [Fin.sum_univ_castSucc]
  have clear : (∑ j : Fin (n+1),B j.castSucc p*v j.castSucc)=0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [st _ _ (by change j.val≤n; have := j.isLt; omega),zero_mul]
  rw [clear,zero_add]

/-- The third-last retained column has exactly two possible receivers. -/
theorem strict_transpose_at_third_last {B : Matrix (Fin (n+3)) (Fin (n+3)) R}
    (st : ∀ i j,i≤j → B i j=0) (v : Fin (n+3)→R) :
    mat B.transpose v (Fin.last n).castSucc.castSucc=
      B (Fin.last (n+2)) (Fin.last n).castSucc.castSucc*v (Fin.last (n+2))+
        B (Fin.last (n+1)).castSucc (Fin.last n).castSucc.castSucc*v (Fin.last (n+1)).castSucc := by
  let i : Fin (n+3) := (Fin.last n).castSucc.castSucc
  change (∑ j : Fin (n+3),B j i*v j)=_
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
  have clear : (∑ j : Fin (n+1),B j.castSucc.castSucc i*v j.castSucc.castSucc)=0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [st _ _ (by change j.val≤n; have := j.isLt; omega),zero_mul]
  rw [clear,zero_add,add_comm]

variable {ι : Type*} [Fintype ι]

theorem reflected_row_at (B : Matrix ι ι R) (w : ι→R) (k : ℕ) (i : ι) :
    reflectedStageRow B w k i=((k+1:ℕ):R)*mat B.transpose (reflectedStageWeight B w k) i-
      w i*(reflectedClock B i)^(k+1) := rfl

end Suffix

noncomputable section
variable {K : Type*} [Field K] {n p : ℕ}

theorem first_seed_at (B : Matrix (Fin n) (Fin n) K) (w : Fin n→K) (i : Fin n) :
    firstSeed B w i=mat B.transpose w i-w i*reflectedClock B i := by
  change reflectedStageRow B w 0 i=_
  rw [reflected_row_at,show reflectedStageWeight B w 0=w from by
    funext k; simp only [reflectedStageWeight,pow_zero,mul_one]]
  simp only [Nat.zero_add,Nat.cast_one,one_mul,pow_one]

/-- When the literal physical column is unused and its own output
weight vanishes, one can delete it at arbitrary ordinary order. -/
theorem strict_crop_one_unused_zero_weight
    {B : Matrix (Fin (n+1)) (Fin (n+1)) K} {w : Fin (n+1)→K}
    (st : ∀ i j,i≤j → B i j=0) (ord : HasOrder p B w) (i : Fin (n+1))
    (dead : ∀ j,B j i=0) (raw : w i=0) :
    ∃ (T : Matrix (Fin n) (Fin n) K) (v : Fin n→K),
        (∀ j k,j≤k → T j k=0) ∧ HasOrder p T v := by
  let S : Finset (Fin (n+1)) := Finset.univ.erase i
  have h : S.card=n := by
    rw [show S=Finset.univ.erase i from rfl,Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ,Fintype.card_fin,Nat.add_sub_cancel]
  have out (j : Fin (n+1)) (hj : j∉S) : j=i := by
    by_contra ne
    exact hj (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩)
  exact ⟨physicalCropMatrix S h B,physicalCropColumn S h w,physical_crop_strict S h st,
    physical_crop_ordinary_order S h (fun j _ k hk=>by rw [out k hk,dead])
      (fun j hj=>by rw [out j hj,raw]) ord⟩

/-- Lift a truly unused live unit site of the literal fold to the
original tableau, provided the advance discrepancy vanishes at that
site and the old terminal itself is off unit. This does not assume
equality of complete incoming rows at the earlier representative. -/
theorem literal_fold_unused_unit_aligns
    {A : Matrix (Fin (n+1)) (Fin (n+1)) K} {b : Fin (n+1)→K}
    (st : ∀ i j,i≤j → A i j=0) (ord : HasOrder p A b) (enough : 2≤p)
    {x : Fin n} (echo : nodes A (Fin.last n)=nodes A x.castSucc)
    (oldOff : reflectedClock A (Fin.last n)≠0) (i : Fin n)
    (raw : literalTerminalFold x b i≠0)
    (unit : reflectedClock (prefixMatrix A (Nat.le_succ n)) i=0)
    (dead : ∀ j,prefixMatrix A (Nat.le_succ n) j i=0)
    (discrepancy : literalTerminalDiscrepancy A x i=0) :
    ∃ (T : Matrix (Fin (n+1)) (Fin (n+1)) K) (w : Fin (n+1)→K),
      (∀ j k,j≤k → T j k=0) ∧ HasOrder p T w ∧ firstSeed T w=0 := by
  let B := prefixMatrix A (Nat.le_succ n)
  have cEq : nodes B=prefixRestrict (Nat.le_succ n) (nodes A) := by
    simpa only [Φ,one_mul] using Φ_prefix st (Nat.le_succ n) (.leaf ◂ .leaf)
  have atI : reflectedClock A i.castSucc=0 := by
    change (1:K)-nodes B i=0 at unit
    rw [cEq] at unit
    exact unit
  have c : nodes A i.castSucc=1 := eq_comm.mp (sub_eq_zero.mp atI)
  have ix : i≠x := by
    intro e
    subst i
    apply oldOff
    change (1:K)-nodes A (Fin.last n)=0
    rw [echo,c,sub_self]
  have unchanged : literalTerminalFold x b i=b i.castSucc := by
    have zero : coordinate (K:=K) x i=0 := by classical simp [coordinate,ix]
    change b i.castSucc+b (Fin.last n)*coordinate x i=b i.castSucc
    rw [zero,mul_zero,add_zero]
  have gone : ∀ j,A j i.castSucc=0 := by
    intro j
    refine Fin.lastCases ?_ (fun k=>?_) j
    · change A (Fin.last n) i.castSucc-A x.castSucc i.castSucc=0 at discrepancy
      rw [show A x.castSucc i.castSucc=0 from dead x,sub_zero] at discrepancy
      exact discrepancy
    · exact dead k
  exact strict_unused_live_unit_aligns st ord enough i.castSucc gone
    (fun h=>raw (unchanged.trans h)) c

#print axioms strict_transpose_at_last
#print axioms strict_transpose_at_second_last
#print axioms strict_transpose_at_third_last
#print axioms reflected_row_at
#print axioms first_seed_at
#print axioms strict_crop_one_unused_zero_weight
#print axioms literal_fold_unused_unit_aligns

end
end RKResearch.Certified.Graded.Reverse
