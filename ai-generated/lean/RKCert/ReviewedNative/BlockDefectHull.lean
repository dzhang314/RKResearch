module
public import RKCert.ReviewedNative.ExplicitDefectHull
public import RKCert.ReviewedNative.GradedPrimitives
public import RKCert.ReviewedNative.HermiteNodeDegree

@[expose] public section
namespace RKResearch.Certified.FilteredStump
open RKResearch FiniteRootedTree FilteredShift TreeStumpMinimal PrescribedTreeStump
open RKCert.LinearFiltration Module Polynomial
open scoped Classical Matrix
noncomputable section
variable {K : Type*} [Field K] {s : ℕ}

def clockSlice (c : Fin s→K) (x : K) : Fin s→K :=
  fun i=>if c i=x then c i else 0

def survivingClocks (c : Fin s→K) (H : Submodule K (Fin s→K)) : Finset K :=
  (Finset.univ.image c).filter (fun x=>clockSlice c x∉H)

theorem zero_not_mem_survivingClocks (c : Fin s→K) (H : Submodule K (Fin s→K)) :
    0∉survivingClocks c H := by
  have he : clockSlice c 0=0 := by
    funext i
    by_cases h : c i=0 <;> simp [clockSlice,h]
  simp [survivingClocks,he]

theorem eval_mem_of_surviving_roots (A : Matrix (Fin s) (Fin s) K)
    (H : Submodule K (Fin s→K)) (P : K[X]) (h0 : P.eval 0=0)
    (hroots : ∀ x∈survivingClocks (Graded.nodes A) H,P.eval x=0) :
    Graded.evalNodes A P∈H := by
  let c := Graded.nodes A
  let X := Finset.univ.image c
  have he : Graded.evalNodes A P=∑ x∈X,(P.eval x/x) • clockSlice c x := by
    funext i
    rw [Finset.sum_apply,Graded.evalNodes_apply]
    change P.eval (c i)=∑ x∈X, (P.eval x/x)*(clockSlice c x i)
    rw [Finset.sum_eq_single (c i)]
    · by_cases hi : c i=0
      · simp [clockSlice,hi,h0]
      · simp [clockSlice,div_mul_cancel₀ _ hi]
    · intro x _ hx
      simp [clockSlice,Ne.symm hx]
    · intro h
      exact (h (Finset.mem_image_of_mem c (Finset.mem_univ i))).elim
  rw [he]
  apply H.sum_mem
  intro x hx
  by_cases h : clockSlice c x∈H
  · exact H.smul_mem _ h
  · have hz := hroots x (Finset.mem_filter.mpr ⟨hx,h⟩)
    simp [hz]

theorem surviving_eval_roots (A : Matrix (Fin s) (Fin s) K)
    (H : Submodule K (Fin s→K))
    (hc : ∀ v∈H,Graded.diag (Graded.nodes A) v∈H)
    (P : K[X]) (h : Graded.evalNodes A P∈H) :
    ∀ x∈survivingClocks (Graded.nodes A) H,P.eval x=0 := by
  intro x hx
  by_contra hn
  have hh := scalar_function_preserves (Graded.nodes A) H hc
    (fun y=>if y=x then x/P.eval x else 0) h
  have he : (fun i=>(if Graded.nodes A i=x then x/P.eval x else 0)*
      Graded.evalNodes A P i)=clockSlice (Graded.nodes A) x := by
    funext i
    by_cases hi : Graded.nodes A i=x
    · simp [clockSlice,hi,div_mul_cancel₀ _ hn]
    · simp [clockSlice,hi]
  rw [he] at hh
  exact (Finset.mem_filter.mp hx).2 hh

/-- A common invariant subspace containing enough monomial defects
cannot leave any clocks surviving in its quotient. The count is of
surviving nonzero clocks, not stages. -/
theorem clock_mem_of_surviving_card (A : Matrix (Fin s) (Fin s) K)
    (H : Submodule K (Fin s→K))
    (hm : ∀ v∈H,Graded.mat A v∈H)
    (hc : ∀ v∈H,Graded.diag (Graded.nodes A) v∈H)
    {r : ℕ} (hr : (survivingClocks (Graded.nodes A) H).card≤r)
    (units : ∀ n≤r+1,((n+1:ℕ):K)≠0)
    (hq : ∀ n≤r+1,monomialStageDefect A n∈H) : Graded.nodes A∈H := by
  let c := Graded.nodes A
  let S := survivingClocks c H
  by_cases hs : S=∅
  · have h := eval_mem_of_surviving_roots A H X (by simp) (by
      change ∀ x∈S, (X:K[X]).eval x=0
      rw [hs]
      simp)
    have he : Graded.evalNodes A X=Graded.nodes A := by funext i; simp
    rwa [he] at h
  have hpos : 0<S.card := by
    by_contra h
    exact hs (Finset.card_eq_zero.mp (by omega))
  let T := insert 0 S
  have hT : T.card=S.card+1 := Finset.card_insert_of_notMem (zero_not_mem_survivingClocks c H)
  let P : K[X] := ∏ x∈T,(X-C x)
  have hPdeg : P.natDegree=T.card := natDegree_finsetProd_X_sub_C_eq_card T id
  have hPmonic : P.Monic := monic_prod_X_sub_C id T
  have hP0 (x : K) (hx : x∈T) : P.eval x=0 := by
    rw [show P=∏ x∈T,(X-C x) from rfl,eval_prod]
    apply Finset.prod_eq_zero hx
    simp
  have hP : Graded.evalNodes A P∈H :=
    eval_mem_of_surviving_roots A H P (hP0 0 (Finset.mem_insert_self _ _))
      (fun x hx=>hP0 x (Finset.mem_insert_of_mem hx))
  have hp : P.natDegree≤r+1 := by rw [hPdeg,hT];exact Nat.add_le_add_right hr 1
  let Q := Graded.primitive P
  have hQ : Graded.evalNodes A Q∈H := by
    have h := Graded.primitive_residual_mem_of_monomials A P hp units hq
    have hh := H.sub_mem (hm _ hP) h
    convert hh using 1
    abel
  have hQ0 : Q.eval 0=0 := by rw [←coeff_zero_eq_eval_zero,Graded.primitive_coeff_zero]
  have hQroots := surviving_eval_roots A H hc Q hQ
  have hder : Q.derivative=P := by
    ext n
    rw [Polynomial.coeff_derivative,Graded.primitive_coeff_succ]
    by_cases hn : n≤r+1
    · simpa only [Nat.cast_add,Nat.cast_one] using div_mul_cancel₀ (P.coeff n) (units n hn)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree<n),zero_div,zero_mul]
  have hQne : Q≠0 := by
    intro h
    rw [h,derivative_zero] at hder
    exact hPmonic.ne_zero hder.symm
  have hroot : ∀ x∈T,Q.IsRoot x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact hQ0
    · exact hQroots x hx
  have hderroot : ∀ x∈T,Q.derivative.IsRoot x := by
    rw [hder]
    exact hP0
  have hdeg := RKCert.ReviewedNative.HermiteNodeDegree.double_roots_card_le Q T hQne hroot hderroot
  have hupper := Graded.primitive_natDegree_le (le_rfl : P.natDegree≤P.natDegree)
  change Q.natDegree≤P.natDegree+1 at hupper
  omega

/-- Vectors supported in the blocks numbered k and later. -/
def blockTail (g : Fin s→ℕ) (k : ℕ) : Submodule K (Fin s→K) where
  carrier := {v | ∀ i,g i<k→v i=0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb i hi
    change a i+b i=0
    rw [ha i hi,hb i hi,add_zero]
  smul_mem' := by
    intro a b hb i hi
    change a*b i=0
    rw [hb i hi,mul_zero]

theorem blockTail_mat_invariant (A : Matrix (Fin s) (Fin s) K)
    (g : Fin s→ℕ) (k : ℕ) (ha : ∀ i j,g i<g j→A i j=0)
    {v : Fin s→K} (hv : v∈blockTail g k) :
    Graded.mat A v∈blockTail g k := by
  intro i hi
  change ∑ j,A i j*v j=0
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : g j<k
  · rw [hv j hj,mul_zero]
  · rw [ha i j (by omega),zero_mul]

theorem blockTail_diag_invariant (c : Fin s→K)
    (g : Fin s→ℕ) (k : ℕ) {v : Fin s→K} (hv : v∈blockTail g k) :
    Graded.diag c v∈blockTail g k := by
  intro i hi
  change c i*v i=0
  rw [hv i hi,mul_zero]

/-- At most r distinct clocks per diagonal block suffice; the size of
a block and the number of repeated clocks outside it are irrelevant. -/
theorem block_clock_mem_of_monomial_defects (A : Matrix (Fin s) (Fin s) K)
    (g : Fin s→ℕ) (ha : ∀ i j,g i<g j→A i j=0)
    (H : Submodule K (Fin s→K))
    (hm : ∀ v∈H,Graded.mat A v∈H)
    (hc : ∀ v∈H,Graded.diag (Graded.nodes A) v∈H)
    {r : ℕ}
    (hr : ∀ k,(((Finset.univ.filter (fun i=>g i=k)).image (Graded.nodes A)).erase 0).card≤r)
    (units : ∀ n≤r+1,((n+1:ℕ):K)≠0)
    (hq : ∀ n≤r+1,monomialStageDefect A n∈H) : Graded.nodes A∈H := by
  let c := Graded.nodes A
  have hstep (k : ℕ) : c∈H⊔blockTail g k := by
    induction k with
    | zero =>
      apply (le_sup_right : blockTail g 0≤H⊔blockTail g 0)
      intro i hi
      omega
    | succ k ih =>
      let W := H⊔blockTail g (k+1)
      have hwm (v : Fin s→K) (hv : v∈W) : Graded.mat A v∈W := by
        obtain ⟨a,hah,b,hb,rfl⟩ := Submodule.mem_sup.mp hv
        rw [map_add]
        exact Submodule.mem_sup.mpr ⟨_,hm _ hah,_,blockTail_mat_invariant A g _ ha hb,rfl⟩
      have hwc (v : Fin s→K) (hv : v∈W) : Graded.diag c v∈W := by
        obtain ⟨a,hah,b,hb,rfl⟩ := Submodule.mem_sup.mp hv
        rw [map_add]
        exact Submodule.mem_sup.mpr ⟨_,hc _ hah,_,blockTail_diag_invariant c g _ hb,rfl⟩
      obtain ⟨a,hah,b,hbt,he⟩ := Submodule.mem_sup.mp ih
      have hs : survivingClocks c W ⊆ (((Finset.univ.filter (fun i=>g i=k)).image c).erase 0) := by
        intro x hx
        have hx0 : x≠0 := by
          intro h
          subst x
          exact zero_not_mem_survivingClocks c W hx
        rw [Finset.mem_erase]
        refine ⟨hx0,?_⟩
        by_contra h
        have hnot (i : Fin s) (hi : g i=k) : c i≠x := by
          intro eq
          exact h (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩,eq⟩)
        have hsa : (fun i=>if c i=x then a i else 0)∈H := by
          have hh := scalar_function_preserves c H hc (fun y=>if y=x then 1 else 0) hah
          convert hh using 1
          funext i
          by_cases hi : c i=x <;> simp [hi]
        have hsb : (fun i=>if c i=x then b i else 0)∈blockTail g (k+1) := by
          intro i hi
          change (if c i=x then b i else 0)=0
          by_cases hk : g i<k
          · simp [hbt i hk]
          · simp [hnot i (by omega)]
        have hmem : clockSlice c x∈W := by
          refine Submodule.mem_sup.mpr ⟨_,hsa,_,hsb,?_⟩
          funext i
          have hh := congrFun he i
          change a i+b i=c i at hh
          by_cases hi : c i=x
          · simp only [Pi.add_apply,clockSlice,hi,ite_true,hh]
          · simp [clockSlice,hi]
        exact (Finset.mem_filter.mp hx).2 hmem
      exact clock_mem_of_surviving_card A W hwm hwc
        ((Finset.card_le_card hs).trans (hr k)) units
        (fun n hn=>(le_sup_left : H≤W) (hq n hn))
  let N := (Finset.univ.image g).sup id+1
  have htail : blockTail (K:=K) g N=⊥ := by
    apply bot_unique
    intro v hv
    rw [Submodule.mem_bot]
    funext i
    have hi : g i≤(Finset.univ.image g).sup id :=
      Finset.le_sup (f:=id) (Finset.mem_image_of_mem g (Finset.mem_univ i))
    exact hv i (by dsimp [N];omega)
  have h := hstep N
  rw [htail,sup_bot_eq] at h
  exact h

/-- The same paired-rank argument works for block-lower triangular
tableaux. The available ordinary order pays the primitive divisors. -/
theorem block_defect_hull_not_orthogonal
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {p j k d r : ℕ}
    (g : Fin s→ℕ) (ha : ∀ i l,g i<g l→A i l=0)
    (hr : ∀ k,(((Finset.univ.filter (fun i=>g i=k)).image (Graded.nodes A)).erase 0).card≤r)
    (ho : HasOrder p A b) (hp : 2≤p) (hj : r+2≤j) (hjp : j≤p) (hd : 0<d) :
    ¬ operatorHull (boundedDefectOperators A d) (Graded.zeroSpace A j)≤
      (operatorHull (boundedStumpOperators (Graded.mat A) d)
        (stumpSpace (Graded.mat A) (Graded.row b) k)).dualCoannihilator := by
  let G := boundedDefectOperators A d
  let U := Graded.zeroSpace A j
  let H := operatorHull G U
  have hclock : Graded.diag (Graded.nodes A)∈G := by
    right
    refine ⟨.leaf ◂ .leaf,?_ ,?_⟩
    · change 2≤d+1
      omega
    · simp [Φ]
  have hA : Graded.mat A∈G := Or.inl rfl
  have hc : Graded.nodes A∈H :=
    block_clock_mem_of_monomial_defects A g ha H
      (fun v hv=>operatorHull_invariant G U hA hv)
      (fun v hv=>operatorHull_invariant G U hclock hv) hr
      (fun n hn=>(ho.natCast_isUnit (by omega) (by omega)).ne_zero)
      (fun n hn=>le_operatorHull G U (Graded.zeroSpace_mono A (by omega)
        (Graded.monomialStageDefect_mem A n)))
  exact clock_hull_not_orthogonal ho hp hc

theorem block_effective_paired_rank_budget
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {p j k d n m r : ℕ}
    (g : Fin s→ℕ) (ha : ∀ i l,g i<g l→A i l=0)
    (hr : ∀ k,(((Finset.univ.filter (fun i=>g i=k)).image (Graded.nodes A)).erase 0).card≤r)
    (ho : HasOrder p A b) (hj : r+2≤j) (hd : 0<d) (hp' : d+1≤p)
    (hpay : j+n*d+k+m*d+1≤p) :
    let H := operatorHull (boundedDefectOperators A d) (Graded.zeroSpace A j)
    let J := operatorHull (boundedStumpOperators (Graded.mat A) d)
      (stumpSpace (Graded.mat A) (Graded.row b) k)
    effectiveRank (Graded.zeroSpace A j) J.dualCoannihilator+
      effectiveRank (stumpSpace (Graded.mat A) (Graded.row b) k) H.dualAnnihilator+n+m≤
      effectiveRank H J.dualCoannihilator :=
  tableau_effective_paired_rank_budget ho hd hp' hpay
    (block_defect_hull_not_orthogonal g ha hr ho (by omega) hj (by omega) hd)



end
end RKResearch.Certified.FilteredStump
