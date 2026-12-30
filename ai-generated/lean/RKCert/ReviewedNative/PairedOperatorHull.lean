module
public import RKCert.ReviewedNative.CoordinateStumpHull
public import RKCert.ReviewedNative.GradedProducts
public import RKCert.PairingFiltration

@[expose] public section
namespace RKResearch.Certified.FilteredStump
open RKResearch FiniteRootedTree FilteredShift TreeStumpMinimal PrescribedTreeStump
open RKCert.LinearFiltration Module
open scoped FiniteRootedTree Classical
noncomputable section
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]

/-- The column operators corresponding to the bounded stump operators. -/
def boundedDefectOperators (A : Matrix ι ι K) (d : ℕ) : Set (Module.End K (ι→K)) :=
  {E | E=Graded.mat A ∨ ∃ t : FiniteRootedTree, t.order.val≤d+1 ∧
    E=LinearMap.mulLeft K (Φ t A)}

theorem boundedDefectOperators_step {A : Matrix ι ι K} {b : ι→K} {p : ℕ}
    (ho : HasOrder p A b) {d j : ℕ} (hd : 0<d) (hp : j+1≤p) (hp' : d+1≤p)
    {E : Module.End K (ι→K)} (he : E∈boundedDefectOperators A d) :
    Graded.zeroSpace A j≤(Graded.zeroSpace A (j+d)).comap E := by
  rcases he with rfl|⟨t,ht,rfl⟩
  · intro v hv
    exact Graded.zeroSpace_mono A (by omega) (Graded.mat_zeroSpace ho j hp hv)
  · intro v hv
    change Φ t A * v∈Graded.zeroSpace A (j+d)
    rw [mul_comm]
    exact Graded.zeroSpace_mul_treeSpace ho hp' hv (Graded.Φ_mem_treeSpace A t ht)

/-- Both ends of a tree-stump pairing can be extended under the same grade
budget. The two rank gains cannot exceed the common stage dimension. -/
theorem tableau_paired_hull_rank_budget
    {A : Matrix ι ι K} {b : ι→K} {p j k d e n m : ℕ}
    (ho : HasOrder p A b) (hd : 0<d) (he : 0<e) (hp' : d+1≤p)
    (hpay : j+n*d+k+m*e+1≤p) :
    min (finrank K (operatorHull (boundedDefectOperators A d) (Graded.zeroSpace A j)))
        (finrank K (Graded.zeroSpace A j)+n) +
    min (finrank K (operatorHull (boundedStumpOperators (Graded.mat A) e)
        (stumpSpace (Graded.mat A) (Graded.row b) k)))
        (finrank K (stumpSpace (Graded.mat A) (Graded.row b) k)+m) ≤ Fintype.card ι := by
  have hf := rank_growth_paid (boundedDefectOperators A d) (Graded.zeroSpace A)
    (fun _ _ h=>Graded.zeroSpace_mono A h) j d n (by
      intro l hl E hE
      rw [Nat.add_mul,one_mul,←Nat.add_assoc]
      apply boundedDefectOperators_step ho hd _ hp' hE
      have hmul := Nat.mul_le_mul_right d (Nat.le_of_lt hl)
      omega)
  have hw := stumpSpace_rank_growth_stride (Graded.mat A) (Graded.row b) e he k m
  have hb := tableau_homogeneousDefects_rank_bound ho (j:=j+n*d) (k:=k+m*e) (by omega)
  rw [homogeneousDefects_matrix_eq] at hb
  exact (Nat.add_le_add hf hw).trans hb

/-- A fully paid forward hull is orthogonal to the seed stumps. -/
theorem tableau_defect_hull_le_coannihilator
    {A : Matrix ι ι K} {b : ι→K} {p j k d n : ℕ}
    (ho : HasOrder p A b) (hd : 0<d) (hp' : d+1≤p)
    (hpay : j+n*d+k+1≤p)
    (hr : finrank K (operatorHull (boundedDefectOperators A d) (Graded.zeroSpace A j)) ≤
      finrank K (Graded.zeroSpace A j)+n) :
    operatorHull (boundedDefectOperators A d) (Graded.zeroSpace A j) ≤
      (stumpSpace (Graded.mat A) (Graded.row b) k).dualCoannihilator := by
  have h := hull_le_paid (boundedDefectOperators A d) (Graded.zeroSpace A)
    (fun _ _ h=>Graded.zeroSpace_mono A h) j d n (by
      intro l hl E hE
      rw [Nat.add_mul,one_mul,←Nat.add_assoc]
      apply boundedDefectOperators_step ho hd _ hp' hE
      have hmul := Nat.mul_le_mul_right d (Nat.le_of_lt hl)
      omega) hr
  refine h.trans ?_
  rw [←homogeneousDefects_matrix_eq]
  exact homogeneousDefects_le_coannihilator (Graded.mat A) (Graded.row b)
    (p:=p) (by intro t ht; rw [algebraWeight_matrix,Graded.row_apply]; exact ho t ht) (by omega)

theorem boundedStumpOperators_eq_dual_image (A : Matrix ι ι K) (d : ℕ) :
    boundedStumpOperators (Graded.mat A) d =
      (fun E : Module.End K (ι→K)=>E.dualMap) '' boundedDefectOperators A d := by
  ext E
  constructor
  · rintro (rfl|⟨t,ht,rfl⟩)
    · exact ⟨Graded.mat A,Or.inl rfl,rfl⟩
    · refine ⟨LinearMap.mulLeft K (Φ t A),Or.inr ⟨t,ht,rfl⟩,?_⟩
      rw [algebraWeight_matrix]
  · rintro ⟨F,hF,rfl⟩
    rcases hF with rfl|⟨t,ht,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨t,ht,by rw [algebraWeight_matrix]⟩

/-- If one invariant hull has already become orthogonal to the opposing
seed, invariance transfers orthogonality to the entire opposing hull. -/
theorem paired_hulls_of_forward_orthogonal
    (A : Matrix ι ι K) (b : ι→K) (d j k : ℕ)
    (h : operatorHull (boundedDefectOperators A d) (Graded.zeroSpace A j) ≤
      (stumpSpace (Graded.mat A) (Graded.row b) k).dualCoannihilator) :
    operatorHull (boundedStumpOperators (Graded.mat A) d)
      (stumpSpace (Graded.mat A) (Graded.row b) k) ≤
      (operatorHull (boundedDefectOperators A d) (Graded.zeroSpace A j)).dualAnnihilator := by
  let H := operatorHull (boundedDefectOperators A d) (Graded.zeroSpace A j)
  apply operatorHull_le_of_invariant
  · intro f hf
    exact (Submodule.mem_dualAnnihilator f).mpr (fun v hv=>
      (Submodule.mem_dualCoannihilator v).mp (h hv) f hf)
  · rw [boundedStumpOperators_eq_dual_image]
    rintro _ ⟨E,hE,rfl⟩ f hf
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro v hv
    exact (Submodule.mem_dualAnnihilator f).mp hf _ (operatorHull_invariant _ _ hE hv)

/-- The corresponding argument on the dual side requires no additional
grade budget: invariance allows every column word to be transferred to the
already-paid dual hull. -/
theorem paired_hulls_of_dual_orthogonal
    (A : Matrix ι ι K) (b : ι→K) (d j k : ℕ)
    (h : Graded.zeroSpace A j ≤
      (operatorHull (boundedStumpOperators (Graded.mat A) d)
        (stumpSpace (Graded.mat A) (Graded.row b) k)).dualCoannihilator) :
    operatorHull (boundedDefectOperators A d) (Graded.zeroSpace A j) ≤
      (operatorHull (boundedStumpOperators (Graded.mat A) d)
        (stumpSpace (Graded.mat A) (Graded.row b) k)).dualCoannihilator := by
  apply operatorHull_le_of_invariant _ h
  intro E hE v hv
  apply (Submodule.mem_dualCoannihilator _).mpr
  intro f hf
  have hEd : E.dualMap∈boundedStumpOperators (Graded.mat A) d := by
    rw [boundedStumpOperators_eq_dual_image]
    exact ⟨E,hE,rfl⟩
  exact (Submodule.mem_dualCoannihilator v).mp hv _ (operatorHull_invariant _ _ hEd hf)

/-- It suffices to pay for saturation of either the forward or the reverse
hull, not both. All words in the common operators can then be paired at
zero, including words much longer than the available order budget. -/
theorem tableau_paired_hulls_orthogonal
    {A : Matrix ι ι K} {b : ι→K} {p j k d n : ℕ}
    (ho : HasOrder p A b) (hd : 0<d) (hp' : d+1≤p)
    (hpay : j+n*d+k+1≤p)
    (hr : finrank K (operatorHull (boundedDefectOperators A d) (Graded.zeroSpace A j)) ≤
      finrank K (Graded.zeroSpace A j)+n ∨
      finrank K (operatorHull (boundedStumpOperators (Graded.mat A) d)
        (stumpSpace (Graded.mat A) (Graded.row b) k)) ≤
      finrank K (stumpSpace (Graded.mat A) (Graded.row b) k)+n) :
    operatorHull (boundedDefectOperators A d) (Graded.zeroSpace A j) ≤
      (operatorHull (boundedStumpOperators (Graded.mat A) d)
        (stumpSpace (Graded.mat A) (Graded.row b) k)).dualCoannihilator := by
  rcases hr with hr|hr
  · have h := paired_hulls_of_forward_orthogonal A b d j k
      (tableau_defect_hull_le_coannihilator ho hd hp' hpay hr)
    intro v hv
    exact (Submodule.mem_dualCoannihilator _).mpr (fun f hf=>
      (Submodule.mem_dualAnnihilator f).mp (h hf) v hv)
  · apply paired_hulls_of_dual_orthogonal
    have h := hull_le_paid (boundedStumpOperators (Graded.mat A) d)
      (stumpSpace (Graded.mat A) (Graded.row b))
      (fun _ _ h=>stumpSpace_mono _ _ h) k d n (by
        intro l hl E hE
        rw [Nat.add_mul,one_mul,←Nat.add_assoc]
        exact boundedStumpOperators_step _ _ d hd _ E hE) hr
    have ho' := homogeneousDefects_le_coannihilator (Graded.mat A) (Graded.row b)
      (p:=p) (j:=j) (k:=k+n*d) (by intro t ht; rw [algebraWeight_matrix,Graded.row_apply]; exact ho t ht)
      (by omega)
    rw [homogeneousDefects_matrix_eq] at ho'
    intro v hv
    exact (Submodule.mem_dualCoannihilator _).mpr (fun f hf=>
      (Submodule.mem_dualCoannihilator v).mp (ho' hv) f (h hf))

/-- Count only the interacting part of the two hulls. The two seed
ranks are measured modulo the opposing annihilator, so inactive or
unobservable components cannot enlarge the right-hand side. -/
theorem tableau_effective_paired_rank_budget
    {A : Matrix ι ι K} {b : ι→K} {p j k d n m : ℕ}
    (ho : HasOrder p A b) (hd : 0<d) (hp' : d+1≤p)
    (hpay : j+n*d+k+m*d+1≤p)
    (hne : ¬ operatorHull (boundedDefectOperators A d) (Graded.zeroSpace A j) ≤
      (operatorHull (boundedStumpOperators (Graded.mat A) d)
        (stumpSpace (Graded.mat A) (Graded.row b) k)).dualCoannihilator) :
    let H := operatorHull (boundedDefectOperators A d) (Graded.zeroSpace A j)
    let J := operatorHull (boundedStumpOperators (Graded.mat A) d)
      (stumpSpace (Graded.mat A) (Graded.row b) k)
    effectiveRank (Graded.zeroSpace A j) J.dualCoannihilator+
      effectiveRank (stumpSpace (Graded.mat A) (Graded.row b) k) H.dualAnnihilator+n+m≤
      effectiveRank H J.dualCoannihilator := by
  let G := boundedDefectOperators A d
  let D := boundedStumpOperators (Graded.mat A) d
  let U := Graded.zeroSpace A j
  let W := stumpSpace (Graded.mat A) (Graded.row b) k
  have hf := wordSpace_le_paid G (Graded.zeroSpace A)
    (fun _ _ h=>Graded.zeroSpace_mono A h) j d n (by
      intro l hl E hE
      rw [Nat.add_mul,one_mul,←Nat.add_assoc]
      apply boundedDefectOperators_step ho hd _ hp' hE
      have hmul := Nat.mul_le_mul_right d (Nat.le_of_lt hl)
      omega)
  have hw := wordSpace_le_paid D (stumpSpace (Graded.mat A) (Graded.row b))
    (fun _ _ h=>stumpSpace_mono _ _ h) k d m (by
      intro l hl E hE
      rw [Nat.add_mul,one_mul,←Nat.add_assoc]
      exact boundedStumpOperators_step _ _ d hd _ E hE)
  have hb := homogeneousDefects_le_coannihilator (Graded.mat A) (Graded.row b)
      (p:=p) (j:=j+n*d) (k:=k+m*d) (by
        intro t ht; rw [algebraWeight_matrix,Graded.row_apply]; exact ho t ht) (by omega)
  rw [homogeneousDefects_matrix_eq] at hb
  have horth : wordSpace G U n≤(wordSpace D W m).dualCoannihilator := by
    intro v hv
    apply (Submodule.mem_dualCoannihilator _).mpr
    intro f hf'
    exact (Submodule.mem_dualCoannihilator _).mp (hb (hf hv)) f (hw hf')
  have hD : D=(fun E : Module.End K (ι→K)=>E.dualMap) '' G :=
    boundedStumpOperators_eq_dual_image A d
  change ¬ operatorHull G U≤(operatorHull D W).dualCoannihilator at hne
  change effectiveRank U (operatorHull D W).dualCoannihilator+
    effectiveRank W (operatorHull G U).dualAnnihilator+n+m≤
    effectiveRank (operatorHull G U) (operatorHull D W).dualCoannihilator
  rw [hD] at horth hne ⊢
  exact effectiveRank_paired_words G U W n m horth hne

/-- In a fully observable tableau, every nonzero defect must still have room
to grow after the paid budget is exhausted. This constrains the rank of the
forward hull, not just the rank of the stump space. -/
theorem defect_hull_rank_obstruction_of_observable
    {A : Matrix ι ι K} {b : ι→K} {p j k d n : ℕ}
    (ho : HasOrder p A b) (hd : 0<d) (hp' : d+1≤p)
    (hpay : j+n*d+k+1≤p)
    (hh : operatorHull (boundedStumpOperators (Graded.mat A) d)
      (stumpSpace (Graded.mat A) (Graded.row b) k)=⊤)
    (hne : Graded.zeroSpace A j≠⊥) :
    finrank K (Graded.zeroSpace A j)+n <
      finrank K (operatorHull (boundedDefectOperators A d) (Graded.zeroSpace A j)) := by
  by_contra! hr
  have h := tableau_paired_hulls_orthogonal ho hd hp' hpay (Or.inl hr)
  rw [hh,Submodule.dualCoannihilator_top] at h
  exact hne (le_bot_iff.mp ((le_operatorHull _ _).trans h))

/-- An explicit tableau has an invariant missing coordinate, the origin.
With full observability, the forward rank obstruction therefore yields
a stage lower bound from the rank of any nonzero seed defect space. -/
theorem explicit_forward_rank_obstruction
    {s p j k d n : ℕ} {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K}
    (ho : HasOrder p A b) (hd : 0<d) (hp' : d+1≤p)
    (hpay : j+n*d+k+1≤p)
    (ha : ∀ i l, i≤l → A i l=0)
    (hh : operatorHull (boundedStumpOperators (Graded.mat A) d)
      (stumpSpace (Graded.mat A) (Graded.row b) k)=⊤)
    (hne : Graded.zeroSpace A j≠⊥) :
    finrank K (Graded.zeroSpace A j)+n+2≤s+1 := by
  let Z := (LinearMap.proj (R:=K) (φ:=fun _ : Fin (s+1)=>K) 0).ker
  have hz : Z≠⊤ := by
    intro he
    have h : (1:Fin (s+1)→K)∈Z := by rw [he];trivial
    exact one_ne_zero (LinearMap.mem_ker.mp h)
  have hH : operatorHull (boundedDefectOperators A d) (Graded.zeroSpace A j)≤Z := by
    apply operatorHull_le_of_invariant _ (Graded.origin_zeroSpace ha j)
    intro E hE v hv
    rcases hE with rfl|⟨t,ht,rfl⟩
    · change Graded.mat A v 0=0
      simp [Matrix.mulVec,dotProduct,ha 0 _ (Fin.zero_le _)]
    · change (Φ t A * v) 0=0
      have h : v 0=0 := LinearMap.mem_ker.mp hv
      simp [h]
  have h1 := Submodule.finrank_mono hH
  have h2 := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hz)
  rw [finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at h2
  have h3 := defect_hull_rank_obstruction_of_observable ho hd hp' hpay hh hne
  omega

/-- In particular, for distinct clocks and joint coordinate coverage,
every nonzero defect seed through grade j requires at least
p-j-k+1 + rank(seed) stages. -/
theorem explicit_forward_rank_obstruction_distinct_clocks
    {s p j k : ℕ} {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K}
    (ho : HasOrder p A b) (hp : 2≤p) (hpay : j+k+1≤p)
    (ha : ∀ i l, i≤l → A i l=0)
    (hb : ∀ i : Fin (s+1), ∃ f ∈ stumpSpace (Graded.mat A) (Graded.row b) k, f (Pi.single i 1)≠0)
    (hsep : Function.Injective (Graded.nodes A))
    (hne : Graded.zeroSpace A j≠⊥) :
    finrank K (Graded.zeroSpace A j)+(p-j-k-1)+2≤s+1 := by
  apply explicit_forward_rank_obstruction (k:=k) (d:=1) ho (by omega) (by omega)
    (by simp only [Nat.mul_one]; omega) ha _ hne
  apply stumpHull_top_of_separating_weights_and_support A b 1 k
  · intro i
    obtain ⟨f,hf,hn⟩ := hb i
    refine ⟨f,hf,?_⟩
    convert hn using 2
    funext l
    by_cases h : l=i <;> simp [h]
  · intro i l hil
    refine ⟨.leaf ◂ .leaf,by decide,?_⟩
    simpa [Φ,Graded.nodes] using (fun h=>hil (hsep h) : Graded.nodes A i≠Graded.nodes A l)

end
end RKResearch.Certified.FilteredStump
