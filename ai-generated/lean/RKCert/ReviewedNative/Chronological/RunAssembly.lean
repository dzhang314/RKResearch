module
public import RKCert.ReviewedNative.Chronological.PhysicalSlice

@[expose] public section
namespace RKResearch.Certified.Graded.Chronological
open Module Matrix
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] {n c : ℕ}

/-- All good cells within a run of a staggered window. The data are
principal-block invariant subspaces and their actual clock escapes. -/
structure GoodRunCells (P : CellPartition n c)
    (D V : ℕ→Submodule K (Fin n→K)) (X B : Matrix (Fin n) (Fin n) K)
    (g₀ g₁ : ℕ) where
  loGrade : Fin c→ℕ
  hiGrade : Fin c→ℕ
  low : ∀ k,g₀≤loGrade k
  high : ∀ k,hiGrade k≤g₁
  orderGrades : ∀ k,loGrade k≤hiGrade k
  sep : ∀ k l,k < l→hiGrade k+2≤loGrade l
  U : ∀ (s : WindowState) (k : Fin c),Submodule K (P.Indices k→K)
  lowFlag : ∀ s k,sectionSpace (stateFlag D V s (loGrade k)) (P.lo k) (P.hi k)≤U s k
  highFlag : ∀ s k,U s k≤sectionSpace (stateFlag D V s (hiGrade k)) (P.lo k) (P.hi k)
  contain : ∀ k,U .defect k≤U .visible k
  primitive : ∀ s k z,z∈U s k→(intervalMatrix (P.lo k) (P.hi k) B).mulVecLin z∈U s k
  clock : ∀ k z,z∈U .defect k→(intervalMatrix (P.lo k) (P.hi k) X).mulVecLin z∈U .visible k
  residual : ∀ k z,z∈U .visible k→(intervalMatrix (P.lo k) (P.hi k) (X*B-B*X-B^2)).mulVecLin z∈U .defect k
  fee : Fin c→ℕ
  fee_eq : ∀ k,clockEscapeDimension (intervalMatrix (P.lo k) (P.hi k) X).mulVecLin (U .defect k)+
    clockEscapeDimension (intervalMatrix (P.lo k) (P.hi k) X).mulVecLin (U .visible k)=fee k

/-- The glue construction and the intrinsic window rank bound combine
into a single run estimate whose premises are literal cell data. -/
theorem staggered_run_rate
    (P : CellPartition n c) (D V : ℕ→Submodule K (Fin n→K))
    (x : Fin n→K) (B : Matrix (Fin n) (Fin n) K)
    (htri : B.IsLowerTriangular) (hD : Monotone D) (hV : Monotone V)
    (hDV : ∀ i,D i≤V i)
    (hBD : ∀ a z,z∈D a→B.mulVecLin z∈D (a+1))
    (hXD : ∀ a z,z∈D a→(diagonal x).mulVecLin z∈D (a+1))
    (hBV : ∀ a z,z∈V a→B.mulVecLin z∈V (a+1))
    (hXV : ∀ a z,z∈V a→(diagonal x).mulVecLin z∈V (a+1))
    (hQ : ∀ a z,z∈V a→(diagonal x*B-B*diagonal x-B^2).mulVecLin z∈D (a+2))
    (g₀ j g₁ : ℕ) (hle : g₀≤j) (hlt : j<g₁)
    (R : GoodRunCells P D V (diagonal x) B g₀ g₁)
    (h : ℕ) (hfee : (∑ k,R.fee k)≤windowMarks D V g₀ g₁)
    (hrank : finrank K (V j)-finrank K (D j)≤quotientImageRank B.mulVecLin (V j) (D (j+1))+h)
    (hchar : ∀ k : ℕ,0<k → k≤(∑ l,R.fee l)+1 → (k:K)≠0) :
    let m := windowMarks D V g₀ g₁
    let n₀ := finrank K (V g₀)-finrank K (D g₀)
    let nj := finrank K (V j)-finrank K (D j)
    min nj n₀-2*m≤(2+∑ k,R.fee k)*(1+h+2*m) := by
  let A := gluedSpace P D g₁ (R.U .defect)
  let C := gluedSpace P V g₁ (R.U .visible)
  have hlow (k : Fin c) : R.loGrade k≤g₁ := (R.orderGrades k).trans (R.high k)
  have hu : ∀ s k,R.U s k≤sectionSpace
      (completedFlag (stateFlag D V s) g₁ (R.hiGrade k)) (P.lo k) (P.hi k) := by
    intro s k
    rw [completedFlag,if_pos (R.high k)]
    exact R.highFlag s k
  have hl : ∀ s k,sectionSpace
      (completedFlag (stateFlag D V s) g₁ (R.loGrade k)) (P.lo k) (P.hi k)≤R.U s k := by
    intro s k
    rw [completedFlag,if_pos (hlow k)]
    exact R.lowFlag s k
  have hf := staggered_frames P D V g₁ x B htri hD hV hDV hBD hXD hBV hXV hQ
    R.U R.hiGrade R.loGrade R.sep hu hl R.contain R.primitive R.clock R.residual
  have hb (s : WindowState) :
      stateFlag D V s g₀≤gluedSpace P (stateFlag D V s) g₁ (R.U s) ∧
      gluedSpace P (stateFlag D V s) g₁ (R.U s)≤stateFlag D V s g₁ := by
    have he := gluedSpace_flag_bounds P (stateFlag D V s) g₁ (stateFlag_mono D V hD hV s)
      g₀ g₁ (R.U s) (fun k=>by
        rw [completedFlag,if_pos (by omega)]
        exact (sectionSpace_mono ((stateFlag_mono D V hD hV s) (R.low k)) _ _).trans (R.lowFlag s k))
      (fun k=>by
        rw [completedFlag,if_pos le_rfl]
        exact (R.highFlag s k).trans (sectionSpace_mono ((stateFlag_mono D V hD hV s) (R.high k)) _ _))
    rwa [completedFlag,if_pos (by omega),completedFlag,if_pos le_rfl] at he
  have hcost : clockEscapeDimension (diagonal x).mulVecLin A+clockEscapeDimension (diagonal x).mulVecLin C=
      ∑ k,R.fee k := by
    change clockEscapeDimension (diagonal x).mulVecLin
      (gluedSpace P (stateFlag D V .defect) g₁ (R.U .defect))+
        clockEscapeDimension (diagonal x).mulVecLin (gluedSpace P (stateFlag D V .visible) g₁ (R.U .visible))=_
    rw [hf.2 .defect,hf.2 .visible,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun k _=>R.fee_eq k)
  exact chronological_run_rate D V x B htri hD hV hDV g₀ j g₁ hle hlt A C hf.1
    (hb .defect).1 (hb .defect).2 (hb .visible).1 (hb .visible).2 h _ hcost hfee hrank hchar


/-- The fully specialized rank-rate estimate on a physical run of an
actual tableau. The only remaining data are its good principal cells. -/
theorem paidWord_run_rate {p : ℕ} {A : Matrix (Fin n) (Fin n) K} {b : Fin n→K}
    (h : RKResearch.Certified.Graded.HasACWordOrder p A b) (hA : A.IsLowerTriangular)
    (a e : ℕ) (he : e≤n) (P : CellPartition (e-a) c)
    (g₀ j g₁ : ℕ) (hle : g₀≤j) (hlt : j<g₁) (hp : j+1<p)
    (R : GoodRunCells P (fun i=>sliceSpace (paidWordDefect A b p i) a e he)
       (fun i=>sliceSpace (acWordSpace A i) a e he)
       (diagonal (fun i=>nodes A (sliceIndex a e he i).val)) (sliceMatrix A a e he) g₀ g₁)
    (hfee : (∑ k,R.fee k)≤sectionMarkCount (paidWordDefect A b p) (acWordSpace A) a e g₀ g₁)
    (hpaid : (∑ k,R.fee k)+1≤p) (hae : a≤e) :
    let m := sectionMarkCount (paidWordDefect A b p) (acWordSpace A) a e g₀ g₁
    let n₀ := ((activePositions (paidWordDefect A b p g₀) (acWordSpace A g₀)).filter
      (fun i=>a≤ i.val ∧ i.val < e)).card
    let nj := ((activePositions (paidWordDefect A b p j) (acWordSpace A j)).filter
      (fun i=>a≤ i.val ∧ i.val < e)).card
    min nj n₀-2*m≤(2+∑ k,R.fee k)*(1+markImbalance (paidWordDefect A b p) (acWordSpace A) j e+2*m) := by
  let D := fun i=>sliceSpace (paidWordDefect A b p i) a e he
  let V := fun i=>sliceSpace (acWordSpace A i) a e he
  let x := fun i=>nodes A (sliceIndex a e he i).val
  let B := sliceMatrix A a e he
  have hD : Monotone D := fun _ _ h=>sliceSpace_mono (paidWordDefect_mono h) a e he
  have hV : Monotone V := fun _ _ h=>sliceSpace_mono (acWordSpace_mono A h) a e he
  have hDV : ∀ i,D i≤V i := fun i=>sliceSpace_mono (paidWordDefect_le i) a e he
  have hB : B.IsLowerTriangular := sliceMatrix_lower A hA a e he
  have hBD (i : ℕ) (z : Fin (e-a)→K) (hz : z∈D i) : B.mulVecLin z∈D (i+1) :=
    sliceSpace_matrix_maps a e he A hA _ _ (paidWordDefect_primitive h i) z hz
  have hBV (i : ℕ) (z : Fin (e-a)→K) (hz : z∈V i) : B.mulVecLin z∈V (i+1) :=
    sliceSpace_matrix_maps a e he A hA _ _ (mat_acWordSpace A i) z hz
  have hXD (i : ℕ) (z : Fin (e-a)→K) (hz : z∈D i) : (diagonal x).mulVecLin z∈D (i+1) := by
    rw [← sliceMatrix_diag (nodes A) a e he]
    exact sliceSpace_matrix_maps a e he _ (diagonal_lower (nodes A)) _ _ (paidWordDefect_clock i) z hz
  have hXV (i : ℕ) (z : Fin (e-a)→K) (hz : z∈V i) : (diagonal x).mulVecLin z∈V (i+1) := by
    rw [← sliceMatrix_diag (nodes A) a e he]
    exact sliceSpace_matrix_maps a e he _ (diagonal_lower (nodes A)) _ _ (by
      rw [clock_matrix_diag]; exact diag_acWordSpace A i) z hz
  have hQ (i : ℕ) (z : Fin (e-a)→K) (hz : z∈V i) :
      (diagonal x*B-B*diagonal x-B^2).mulVecLin z∈D (i+2) := by
    rw [show B=sliceMatrix A a e he from rfl,← sliceMatrix_residual (nodes A) A hA a e he]
    exact sliceSpace_matrix_maps a e he _ (((diagonal_lower (nodes A)).mul hA).sub
      (hA.mul (diagonal_lower (nodes A))) |>.sub (hA.pow 2)) _ _ (paidWordDefect_residual h i) z hz
  have hmarks : windowMarks D V g₀ g₁=sectionMarkCount (paidWordDefect A b p) (acWordSpace A) a e g₀ g₁ := by
    dsimp only [windowMarks,sectionMarkCount,D,V]
    simp only [sliceSpace_finrank]
  have hdim (i : ℕ) : finrank K (V i)-finrank K (D i)=
      ((activePositions (paidWordDefect A b p i) (acWordSpace A i)).filter (fun k=>a≤ k.val ∧ k.val < e)).card := by
    dsimp only [D,V]
    rw [sliceSpace_finrank,sliceSpace_finrank,activePositions_interval_card _ _ (paidWordDefect_le i) a e hae]
  have hrank : finrank K (V j)-finrank K (D j)≤quotientImageRank B.mulVecLin (V j) (D (j+1))+
      markImbalance (paidWordDefect A b p) (acWordSpace A) j e := by
    dsimp only [B,V,D]
    rw [sliceSpace_finrank,sliceSpace_finrank,slice_quotientImageRank]
    exact paidWord_section_rank_bound h hA j a e hp hae
  have hr := staggered_run_rate P D V x B hB hD hV hDV hBD hXD hBV hXV hQ g₀ j g₁ hle hlt R
    (markImbalance (paidWordDefect A b p) (acWordSpace A) j e) (hmarks.symm ▸ hfee) hrank
    (fun k hk hp'=>(h.hasQuadratureOrder.isUnit (n:=k) hk (hp'.trans hpaid)).ne_zero)
  dsimp only at hr
  rw [hmarks,hdim,hdim] at hr
  exact hr


/-- A good physical cell before it is assigned to a run. -/
structure PaidCellWitness {p : ℕ} (A : Matrix (Fin n) (Fin n) K) (b : Fin n→K)
    (a e g T : ℕ) where
  U : WindowState→Submodule K (intervalCoordinates a e n→K)
  lo : ∀ s,sectionSpace (stateFlag (paidWordDefect A b p) (acWordSpace A) s g) a e≤U s
  hi : ∀ s,U s≤sectionSpace (stateFlag (paidWordDefect A b p) (acWordSpace A) s (g+T)) a e
  contain : U .defect≤U .visible
  primitive : ∀ s z,z∈U s→(intervalMatrix a e A).mulVecLin z∈U s
  clock : ∀ z∈U .defect,(intervalMatrix a e (diagonal (nodes A))).mulVecLin z∈U .visible
  residual : ∀ z∈U .visible,(intervalMatrix a e (diagonal (nodes A)*A-A*diagonal (nodes A)-A^2)).mulVecLin z∈U .defect
  fee : ℕ
  fee_eq : clockEscapeDimension (intervalMatrix a e (diagonal (nodes A))).mulVecLin (U .defect)+
      clockEscapeDimension (intervalMatrix a e (diagonal (nodes A))).mulVecLin (U .visible)=fee

theorem paidCellWitness_exists {p : ℕ} {A : Matrix (Fin n) (Fin n) K} {b : Fin n→K}
    (h : RKResearch.Certified.Graded.HasACWordOrder p A b) (hA : A.IsLowerTriangular)
    (a e g T : ℕ) (hae : a≤e) :
    ∃ φ : ℕ,φ≤2 ∧ (T-27)*φ≤sectionMarkCount (paidWordDefect A b p) (acWordSpace A) a e g (g+T) ∧
      (φ=2 ∨ ∃ W : PaidCellWitness (p:=p) A b a e g T,W.fee=φ) := by
  obtain ⟨φ,hφ,hfee,hpair⟩ := paidWord_section_window_fee h hA a e g T hae
  refine ⟨φ,hφ,?_,?_⟩
  · rw [← sectionMarkCount_birth _ _ paidWordDefect_mono (fun _ _ h=>acWordSpace_mono A h) a e g T hae]
    exact hfee
  · rcases hpair with ho|⟨U,V,hUl,hUu,hVl,hVu,hUV,hBU,hBV,hXU,hQV,hcost⟩
    · exact Or.inl ho
    · right
      let W : WindowState→Submodule K (intervalCoordinates a e n→K) := fun s=>match s with
        | .defect => U | .visible => V
      refine ⟨⟨W,?_,?_,hUV,?_,?_,?_,φ,?_⟩,rfl⟩
      · intro s; cases s
        · simpa only [Nat.add_zero,stateFlag,W] using hUl
        · simpa only [Nat.add_zero,stateFlag,W] using hVl
      · intro s; cases s <;> assumption
      · intro s; cases s <;> assumption
      · rw [intervalMatrix_diag]
        exact hXU
      · rw [intervalMatrix_residual a e (nodes A) A hA]
        exact hQV
      · rw [intervalMatrix_diag]
        exact hcost

/-- Transport all good physical cells to their positions within a run,
keeping their exact fee, rather than assigning a fresh fee to the run. -/
def goodRunCellsOfPaid {p : ℕ} (A : Matrix (Fin n) (Fin n) K) (b : Fin n→K) (hA : A.IsLowerTriangular)
    (a e : ℕ) (he : e≤n) (P : CellPartition (e-a) c)
    (hhi : ∀ k,P.hi k≤e-a) (hlo : ∀ k,P.lo k≤P.hi k)
    (g₀ g₁ T : ℕ) (τ : Fin c→ℕ)
    (hstart : ∀ k,g₀≤τ k) (hend : ∀ k,τ k+T≤g₁) (hsep : ∀ k l,k < l→τ k+T+2≤τ l)
    (W : ∀ k,PaidCellWitness (p:=p) A b (a+P.lo k) (a+P.hi k) (τ k) T) :
    GoodRunCells P (fun i=>sliceSpace (paidWordDefect A b p i) a e he)
       (fun i=>sliceSpace (acWordSpace A i) a e he)
       (diagonal (fun i=>nodes A (sliceIndex a e he i).val)) (sliceMatrix A a e he) g₀ g₁ := by
  let E := fun k=>nestedCellEquiv (K:=K) a e he (P.lo k) (P.hi k) (hhi k)
  let F := fun s i=>stateFlag (paidWordDefect A b p) (acWordSpace A) s i
  let G := fun s k=>(W k).U s |>.map (E k).toLinearMap
  have htransport (M : Matrix (Fin n) (Fin n) K) (s t : WindowState) (k : Fin c)
      (h : ∀ z∈(W k).U s,(intervalMatrix (a+P.lo k) (a+P.hi k) M).mulVecLin z∈(W k).U t) :
      ∀ z∈G s k,(intervalMatrix (P.lo k) (P.hi k) (sliceMatrix M a e he)).mulVecLin z∈G t k := by
    rintro _ ⟨z,hz,rfl⟩
    change (intervalMatrix (P.lo k) (P.hi k) (sliceMatrix M a e he)).mulVecLin (E k z)∈_
    rw [nestedCellEquiv_action M a e he (P.lo k) (P.hi k) (hhi k)]
    exact Submodule.mem_map_of_mem (h z hz)
  refine ⟨τ,fun k=>τ k+T,hstart,hend,(fun k=>Nat.le_add_right _ _),hsep,G,?_,?_,?_,?_,?_,?_,fun k=>(W k).fee,?_⟩
  · intro s k
    have hh := Submodule.map_mono (f:=(E k).toLinearMap) ((W k).lo s)
    change (sectionSpace (F s (τ k)) (a+P.lo k) (a+P.hi k)).map (E k).toLinearMap≤G s k at hh
    rw [← nestedCellEquiv_section _ a e he (P.lo k) (P.hi k) (hhi k) (hlo k)] at hh
    cases s <;> exact hh
  · intro s k
    have hh := Submodule.map_mono (f:=(E k).toLinearMap) ((W k).hi s)
    change G s k≤(sectionSpace (F s (τ k+T)) (a+P.lo k) (a+P.hi k)).map (E k).toLinearMap at hh
    rw [← nestedCellEquiv_section _ a e he (P.lo k) (P.hi k) (hhi k) (hlo k)] at hh
    cases s <;> exact hh
  · intro k
    exact Submodule.map_mono (W k).contain
  · intro s k
    exact htransport A s s k ((W k).primitive s)
  · intro k
    rw [← sliceMatrix_diag (nodes A) a e he]
    exact htransport (diagonal (nodes A)) .defect .visible k (W k).clock
  · intro k
    rw [← sliceMatrix_residual (nodes A) A hA a e he]
    exact htransport _ .visible .defect k (W k).residual
  · intro k
    rw [← sliceMatrix_diag (nodes A) a e he]
    change clockEscapeDimension (intervalMatrix (P.lo k) (P.hi k) (sliceMatrix (diagonal (nodes A)) a e he)).mulVecLin
      ((W k).U .defect |>.map (E k).toLinearMap)+
      clockEscapeDimension (intervalMatrix (P.lo k) (P.hi k) (sliceMatrix (diagonal (nodes A)) a e he)).mulVecLin
      ((W k).U .visible |>.map (E k).toLinearMap)=_
    have h (z : intervalCoordinates (a+P.lo k) (a+P.hi k) n→K) :
        E k ((intervalMatrix (a+P.lo k) (a+P.hi k) (diagonal (nodes A))).mulVecLin z)=
        (intervalMatrix (P.lo k) (P.hi k) (sliceMatrix (diagonal (nodes A)) a e he)).mulVecLin (E k z) :=
      (nestedCellEquiv_action (diagonal (nodes A)) a e he (P.lo k) (P.hi k) (hhi k) z).symm
    rw [clockEscapeDimension_equiv (E k) _ _ h,clockEscapeDimension_equiv (E k) _ _ h]
    exact (W k).fee_eq

theorem goodRunCellsOfPaid_fee {p : ℕ} (A : Matrix (Fin n) (Fin n) K) (b : Fin n→K) (hA : A.IsLowerTriangular)
    (a e : ℕ) (he : e≤n) (P : CellPartition (e-a) c)
    (hhi : ∀ k,P.hi k≤e-a) (hlo : ∀ k,P.lo k≤P.hi k)
    (g₀ g₁ T : ℕ) (τ : Fin c→ℕ)
    (hstart : ∀ k,g₀≤τ k) (hend : ∀ k,τ k+T≤g₁) (hsep : ∀ k l,k < l→τ k+T+2≤τ l)
    (W : ∀ k,PaidCellWitness (p:=p) A b (a+P.lo k) (a+P.hi k) (τ k) T) (k : Fin c) :
    (goodRunCellsOfPaid A b hA a e he P hhi hlo g₀ g₁ T τ hstart hend hsep W).fee k=(W k).fee := rfl


/-- Section dimensions add over the actual cell partition, because the
completed chronological pivot frame maps their product to the flag. -/
theorem cellPartition_section_finrank (P : CellPartition n c) (W : Submodule K (Fin n→K)) :
    (∑ k,finrank K (sectionSpace W (P.lo k) (P.hi k)))=finrank K W := by
  let F : ℕ→Submodule K (Fin n→K) := fun _=>W
  have hf : Monotone F := fun _ _ _=>le_rfl
  have he := globalChart_section_product P F 0 hf 0
  have hr := congrArg (fun U : Submodule K (Fin n→K)=>finrank K U) he
  rw [LinearEquiv.finrank_map_eq,P.directSpace_finrank] at hr
  have hr' : (∑ k,finrank K (localChartSpace P F 0 k (sectionSpace W (P.lo k) (P.hi k))))=finrank K W := by
    have ht : completedFlag F 0 0=W := by simp [completedFlag,F]
    rwa [ht] at hr
  rw [← hr']
  apply Finset.sum_congr rfl
  intro k _
  exact ((cellChartEquiv P F 0 k).symm.finrank_map_eq (sectionSpace W (P.lo k) (P.hi k))).symm

theorem cellPartition_sectionMarkCount_sum (P : CellPartition n c)
    (D V : ℕ→Submodule K (Fin n→K)) (hD : Monotone D) (hV : Monotone V)
    (g t : ℕ) (hgt : g≤t) :
    (∑ k,sectionMarkCount D V (P.lo k) (P.hi k) g t)=windowMarks D V g t := by
  unfold sectionMarkCount windowMarks
  rw [Finset.sum_add_distrib,Finset.sum_tsub_distrib _ (fun k _=>Submodule.finrank_mono (sectionSpace_mono (hD hgt) (P.lo k) (P.hi k))),
    Finset.sum_tsub_distrib _ (fun k _=>Submodule.finrank_mono (sectionSpace_mono (hV hgt) (P.lo k) (P.hi k)))]
  simp only [cellPartition_section_finrank]

theorem sectionMarkCount_mono_grades (D V : ℕ→Submodule K (Fin n→K)) (hD : Monotone D) (hV : Monotone V)
    (a e g₀ g₁ τ t : ℕ) (hlo : g₀≤τ) (hhi : t≤g₁) :
    sectionMarkCount D V a e τ t≤sectionMarkCount D V a e g₀ g₁ := by
  have h1 := Submodule.finrank_mono (sectionSpace_mono (hD hlo) a e)
  have h2 := Submodule.finrank_mono (sectionSpace_mono (hD hhi) a e)
  have h3 := Submodule.finrank_mono (sectionSpace_mono (hV hlo) a e)
  have h4 := Submodule.finrank_mono (sectionSpace_mono (hV hhi) a e)
  unfold sectionMarkCount
  omega

theorem physicalRun_cellMarkCount_sum {a e : ℕ} (P : CellPartition (e-a) c)
    (D V : ℕ→Submodule K (Fin n→K)) (hD : Monotone D) (hV : Monotone V)
    (he : e≤n) (hhi : ∀ k,P.hi k≤e-a) (hlo : ∀ k,P.lo k≤P.hi k)
    (g t : ℕ) (hgt : g≤t) :
    (∑ k,sectionMarkCount D V (a+P.lo k) (a+P.hi k) g t)=sectionMarkCount D V a e g t := by
  have hh := cellPartition_sectionMarkCount_sum P
    (fun i=>sliceSpace (D i) a e he) (fun i=>sliceSpace (V i) a e he)
    (fun _ _ h=>sliceSpace_mono (hD h) a e he) (fun _ _ h=>sliceSpace_mono (hV h) a e he) g t hgt
  dsimp only [sectionMarkCount,windowMarks] at hh ⊢
  simp only [sliceSpace_finrank] at hh
  have hs (k : Fin c) (W : Submodule K (Fin n→K)) :
      finrank K (sectionSpace (sliceSpace W a e he) (P.lo k) (P.hi k))=
        finrank K (sectionSpace W (a+P.lo k) (a+P.hi k)) :=
    sectionSpace_slice_finrank W a e he _ _ (hhi k) (hlo k)
  simpa only [hs] using hh

/-- Complete local run estimate from paid physical cells, including
the mark and characteristic budgets; no further abstract rank input. -/
theorem paidWord_good_run_rate {p : ℕ} {A : Matrix (Fin n) (Fin n) K} {b : Fin n→K}
    (h : RKResearch.Certified.Graded.HasACWordOrder p A b) (hA : A.IsLowerTriangular)
    (a e : ℕ) (he : e≤n) (hae : a≤e) (P : CellPartition (e-a) c)
    (hhi : ∀ k,P.hi k≤e-a) (hlo : ∀ k,P.lo k≤P.hi k)
    (g₀ j g₁ T : ℕ) (hle : g₀≤j) (hlt : j<g₁) (hp : j+1<p) (hT : 27<T)
    (τ : Fin c→ℕ) (hstart : ∀ k,g₀≤τ k) (hend : ∀ k,τ k+T≤g₁)
    (hsep : ∀ k l,k < l→τ k+T+2≤τ l)
    (W : ∀ k,PaidCellWitness (p:=p) A b (a+P.lo k) (a+P.hi k) (τ k) T)
    (hfee : ∀ k,(T-27)*(W k).fee≤sectionMarkCount (paidWordDefect A b p) (acWordSpace A)
        (a+P.lo k) (a+P.hi k) (τ k) (τ k+T))
    (hgood : ∀ k,(W k).fee≤1) (hpaid : c+1≤p) :
    let m := sectionMarkCount (paidWordDefect A b p) (acWordSpace A) a e g₀ g₁
    let n₀ := ((activePositions (paidWordDefect A b p g₀) (acWordSpace A g₀)).filter
      (fun i=>a≤ i.val ∧ i.val < e)).card
    let nj := ((activePositions (paidWordDefect A b p j) (acWordSpace A j)).filter
      (fun i=>a≤ i.val ∧ i.val < e)).card
    min nj n₀-2*m≤(2+∑ k,(W k).fee)*(1+markImbalance (paidWordDefect A b p) (acWordSpace A) j e+2*m) := by
  let R := goodRunCellsOfPaid A b hA a e he P hhi hlo g₀ g₁ T τ hstart hend hsep W
  have hr (k : Fin c) : R.fee k=(W k).fee := rfl
  have hsum : (∑ k,R.fee k)≤sectionMarkCount (paidWordDefect A b p) (acWordSpace A) a e g₀ g₁ := by
    rw [← physicalRun_cellMarkCount_sum P _ _ paidWordDefect_mono (fun _ _ h=>acWordSpace_mono A h)
      he hhi hlo g₀ g₁ (by omega)]
    apply Finset.sum_le_sum
    intro k _
    rw [hr]
    have hlocal := (Nat.le_mul_of_pos_left (W k).fee (by omega : 0<T-27)).trans (hfee k)
    exact hlocal.trans (sectionMarkCount_mono_grades _ _ paidWordDefect_mono (fun _ _ h=>acWordSpace_mono A h)
      _ _ _ _ _ _ (hstart k) (hend k))
  have htotal : (∑ k,R.fee k)≤c := by
    have hh := Finset.sum_le_sum (s:=Finset.univ) (fun k _=>hgood k)
    simpa only [hr,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] using hh
  have hh := paidWord_run_rate h hA a e he P g₀ j g₁ hle hlt hp R hsum (by omega) hae
  dsimp only at hh
  simpa only [hr] using hh

end
end RKResearch.Certified.Graded.Chronological
