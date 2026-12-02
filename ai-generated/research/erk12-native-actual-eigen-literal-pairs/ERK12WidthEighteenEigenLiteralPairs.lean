module

public import ERK12WidthEighteenEigenLiteralRank
public import ERKPaidCubicTail

@[expose] public section

/-! # Same-clock paid contrasts on the genuine one-terminal fold -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse FiniteRootedTree Module
open scoped Matrix FiniteRootedTree

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

omit [CharZero K] in
private theorem point_on {n : ℕ} (i : Fin n) : coordinate (K:=K) i i=1 := by
  classical
  simp [coordinate]

omit [CharZero K] in
private theorem point_off {n : ℕ} {i j : Fin n} (off : j≠i) : coordinate (K:=K) i j=0 := by
  classical
  simp [coordinate,off]

omit [CharZero K] in
private theorem two_positions_clock_eigen {n : ℕ} (c : Fin n→K) {i j : Fin n}
    (same : c i=c j) (a d : K) :
    diag c (a • coordinate i-d • coordinate j)=c i • (a • coordinate i-d • coordinate j) := by
  funext k
  simp only [diag_apply,Pi.smul_apply,smul_eq_mul]
  by_cases hi : k=i
  · subst k
    rfl
  · by_cases hj : k=j
    · subst k
      rw [same]
    · simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,point_off hi,point_off hj,mul_zero,sub_self]

/-- The mass-balanced difference of two distinct live retained stages
at one clock never belongs to true reduced grade nine. The actual
pure pairing and clock-fibre lift would force this entire grade to
be the kernel of an equal-clock physical contrast, contrary to its
measured noninvariance. -/
theorem actual_eigen_literal_paid_pair_false
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    {x i j : Fin 17} (frame : EigenLiteralFrame A b x)
    (escape : ¬(annih (treeSpace A 9)).map (diag (nodes A))≤annih (treeSpace A 9))
    (ij : i≠j) :
    let B := prefixMatrix A (Nat.le_succ 17)
    let w := literalTerminalFold x b
    nodes B i=nodes B j → w i≠0 → w j≠0 →
      w j • coordinate i-w i • coordinate j∈treeSpace B 9 → False := by
  let B := prefixMatrix A (Nat.le_succ 17)
  let w := literalTerminalFold x b
  let F : (Fin 18→K) →ₗ[K] (Fin 17→K) := prefixRestrict (Nat.le_succ 17)
  let S := literalTerminalCopy (K:=K) x
  let v : Fin 17→K := w j • coordinate i-w i • coordinate j
  let Q : Fin 17→K := coordinate i-coordinate j
  change nodes B i=nodes B j → w i≠0 → w j≠0 → v∈treeSpace B 9 → False
  intro same wi wj paid
  have nodes_eq : nodes B=F (nodes A) := by
    simpa only [Φ,one_mul] using Φ_prefix strict (Nat.le_succ 17) (.leaf ◂ .leaf)
  have sameA : nodes A i.castSucc=nodes A j.castSucc := by
    rw [nodes_eq] at same
    exact same
  have sixth := actual_eigen_literal_ninth_clock_drops_six strict ho f6 nonaligned frame escape
    paid (two_positions_clock_eigen (nodes B) same (w j) (w i))
  have sixthA : S v∈treeSpace A 6 :=
    (eigen_literal_copy_grade_iff strict frame (by decide : 6≤10) v).mp sixth
  have pure (f : Fin 18→K) (hf : f∈zeroSpace A 5) : f i.castSucc=f j.castSucc := by
    have f10 := treeSpace_mono A (by decide : 5≤10) (zeroSpace_le_treeSpace A 5 hf)
    have ef : S (F f)=f := literalTerminalCopy_restrict x f (frame.exactRead f f10)
    have pp := probe_zeroSpace (k:=0) ho (by decide : 0+(5+6)+1≤12)
      (zeroSpace_mul_treeSpace ho (by decide : 6+1≤12) hf sixthA)
    have pp0 : row b (S v*f)=0 := by
      simpa only [mul_comm (S v) f,probe,pow_zero,mul_one] using LinearMap.mem_ker.mp pp
    have hh : row w (v*F f)=0 := by
      rw [show w=literalTerminalFold x b from rfl,literalTerminalFold_read,
        literalTerminalCopy_mul]
      change row b (S v*S (F f))=0
      rw [ef]
      exact pp0
    have pe (k : Fin 17) : row w (coordinate k*F f)=w k*f k.castSucc := by
      rw [mul_comm]
      change row w (diag (F f) (coordinate k))=_
      rw [←row_diag,row_coordinate,diag_apply,prefixRestrict_apply,mul_comm]
      rfl
    change row w ((w j • coordinate i-w i • coordinate j)*F f)=0 at hh
    rw [sub_mul,smul_mul_assoc,smul_mul_assoc,map_sub,map_smul,map_smul,
      smul_eq_mul,smul_eq_mul,pe,pe] at hh
    have prod : w i*w j*(f i.castSucc-f j.castSucc)=0 := by linear_combination hh
    exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left (mul_ne_zero wi wj))
  have low (u : Fin 18→K) (hu : u∈treeSpace A 5) : u i.castSucc=u j.castSucc := by
    rw [treeSpace_coeff_sup ho (q:=5) (by decide)] at hu
    obtain ⟨_,⟨a,rfl⟩,f,hf,rfl⟩ := Submodule.mem_sup.mp hu
    have poly : coeffEval A 5 a i.castSucc=coeffEval A 5 a j.castSucc := by
      simp only [coeffEval_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,normTree_clockTree,sameA]
    simp only [Pi.add_apply,poly,pure f hf]
  have same_on_nine (u : Fin 17→K) (hu : u∈treeSpace B 9) : u i=u j := by
    have h : S u∈treeSpace A 9 :=
      (eigen_literal_copy_grade_iff strict frame (by decide : 9≤10) u).mp hu
    obtain ⟨a,ha,read⟩ := actual_minimum_nonaligned_grade_nine_fibre_lift strict ho f6
      nonaligned (nodes A i.castSucc) h
    have eq := (read i.castSucc rfl).symm.trans ((low a ha).trans (read j.castSucc sameA.symm))
    simpa only [S,literalTerminalCopy_prefix_apply] using eq
  have Qread (u : Fin 17→K) : row Q u=u i-u j := by
    rw [row_apply,dotProduct_comm,←row_apply]
    change row u (coordinate i-coordinate j)=_
    rw [map_sub,row_coordinate,row_coordinate]
  have belongs : Q∈annih (treeSpace B 9) := by
    apply mem_annih.mpr
    intro u hu
    rw [Qread,same_on_nine u hu,sub_self]
  have Qne : Q≠0 := by
    intro e
    have t := congrFun e i
    exact one_ne_zero (by
      simpa only [Q,Pi.sub_apply,point_on,point_off ij,sub_zero,Pi.zero_apply] using t)
  obtain ⟨shape,_,ker⟩ := actual_eigen_literal_reverse_shape strict ho f6 nonaligned frame escape
  change annih (treeSpace B 9)=K∙firstSeed B w at shape
  rw [shape] at belongs
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp belongs
  have an : a≠0 := by
    intro e
    rw [e,zero_smul] at ha
    exact Qne ha.symm
  apply eigen_literal_ninth_clock_escape strict frame escape
  rintro _ ⟨u,hu,rfl⟩
  apply (ker _).mp
  have rowQ : row Q (diag (nodes B) u)=0 := by
    rw [Qread,diag_apply,diag_apply,same,same_on_nine u hu,sub_self]
  rw [←ha,row_apply,smul_dotProduct,smul_eq_mul,←row_apply] at rowQ
  exact (mul_eq_zero.mp rowQ).resolve_left an

/-- Any two retained positions in the last three at one nonunit
abscissa have proportional folded mass and folded first discrepancy,
before assuming individual liveness. This is the ordinary order
eleven cubic payment on a paid same-clock column. -/
theorem actual_eigen_literal_equal_clock_tail_ratio
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    {x i j : Fin 17} (frame : EigenLiteralFrame A b x)
    (escape : ¬(annih (treeSpace A 9)).map (diag (nodes A))≤annih (treeSpace A 9))
    (hi : 14 ≤ i.val) (hj : 14 ≤ j.val) :
    let B := prefixMatrix A (Nat.le_succ 17)
    let w := literalTerminalFold x b
    let d := firstSeed B w
    reflectedClock B i=reflectedClock B j → reflectedClock B i≠0 →
      w i*d j=w j*d i := by
  let B := prefixMatrix A (Nat.le_succ 17)
  let w := literalTerminalFold x b
  let d := firstSeed B w
  let v : Fin 17→K := d j • coordinate i-d i • coordinate j
  change reflectedClock B i=reflectedClock B j → reflectedClock B i≠0 → w i*d j=w j*d i
  intro same nz
  obtain ⟨_,_,ker⟩ := actual_eigen_literal_reverse_shape strict ho f6 nonaligned frame escape
  have pay : v∈treeSpace B 9 := by
    apply (ker _).mp
    change row d (d j • coordinate i-d i • coordinate j)=0
    rw [map_sub,map_smul,map_smul,row_coordinate,row_coordinate,smul_eq_mul,smul_eq_mul]
    ring
  have c : nodes B i=nodes B j := by
    change 1-nodes B i=1-nodes B j at same
    linear_combination -same
  have six := actual_eigen_literal_ninth_clock_drops_six strict ho f6 nonaligned frame escape
    pay (two_positions_clock_eigen (nodes B) c (d j) (d i))
  have seven := treeSpace_mono B (by decide : 6≤7) six
  have head (k : Fin 17) (h : k.val<14) : v k=0 := by
    have ki : k≠i := fun e=>by subst k; omega
    have kj : k≠j := fun e=>by subst k; omega
    simp only [v,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,point_off ki,point_off kj,
      mul_zero,sub_self]
  have p := order_eleven_paid_cubic_last_three_zero frame.orderEleven
    (prefix_strict_lower strict (Nat.le_succ 17)) seven 14 (by decide) head
  change row (reflectedStageWeight B w 3) (d j • coordinate i-d i • coordinate j)=0 at p
  rw [map_sub,map_smul,map_smul,row_coordinate,row_coordinate,smul_eq_mul,smul_eq_mul] at p
  change d j*(w i*(reflectedClock B i)^3)-d i*(w j*(reflectedClock B j)^3)=0 at p
  rw [←same] at p
  have eq : (w i*d j-w j*d i)*(reflectedClock B i)^3=0 := by linear_combination p
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (pow_ne_zero 3 nz))

/-- In particular two live stages in the last three retained positions
cannot share the same nonunit abscissa. -/
theorem actual_eigen_literal_live_tail_clock_ne
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    {x i j : Fin 17} (frame : EigenLiteralFrame A b x)
    (escape : ¬(annih (treeSpace A 9)).map (diag (nodes A))≤annih (treeSpace A 9))
    (ij : i≠j) (hi : 14 ≤ i.val) (hj : 14 ≤ j.val) :
    let B := prefixMatrix A (Nat.le_succ 17)
    let w := literalTerminalFold x b
    w i≠0 → w j≠0 → reflectedClock B i≠0 → reflectedClock B i≠reflectedClock B j := by
  let B := prefixMatrix A (Nat.le_succ 17)
  let w := literalTerminalFold x b
  let d := firstSeed B w
  change w i≠0 → w j≠0 → reflectedClock B i≠0 → reflectedClock B i≠reflectedClock B j
  intro wi wj nz same
  have eq := actual_eigen_literal_equal_clock_tail_ratio strict ho f6 nonaligned frame escape
    hi hj same nz
  have c : nodes B i=nodes B j := by
    change 1-nodes B i=1-nodes B j at same
    linear_combination -same
  obtain ⟨_,_,ker⟩ := actual_eigen_literal_reverse_shape strict ho f6 nonaligned frame escape
  apply actual_eigen_literal_paid_pair_false strict ho f6 nonaligned frame escape ij c wi wj
  apply (ker _).mp
  change row d (w j • coordinate i-w i • coordinate j)=0
  rw [map_sub,map_smul,map_smul,row_coordinate,row_coordinate,smul_eq_mul,smul_eq_mul]
  exact sub_eq_zero.mpr eq.symm

#print axioms actual_eigen_literal_paid_pair_false
#print axioms actual_eigen_literal_equal_clock_tail_ratio
#print axioms actual_eigen_literal_live_tail_clock_ne

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
