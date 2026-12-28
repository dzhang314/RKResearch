module
public import RKCert.ReviewedNative.Chronological.MarkSmoothing

@[expose] public section
namespace RKResearch.Certified.Graded.Chronological
open Module Matrix
open scoped Classical
noncomputable section
variable {K : Type*} [Field K]

/-- The window fee estimate on the literal ordered index type of
a physical cell. All ranks and fees are preserved by reindexing. -/
theorem ordered_window_fee_bound {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    (D V : ℕ→Submodule K (ι→K)) (x : ι→K) (B : Matrix ι ι K)
    (htri : B.IsLowerTriangular) (hD : Monotone D) (hV : Monotone V)
    (hDV : ∀ i,D i≤V i)
    (hBD : ∀ a z,z∈D a→B.mulVecLin z∈D (a+1))
    (hXD : ∀ a z,z∈D a→(diagonal x).mulVecLin z∈D (a+1))
    (hBV : ∀ a z,z∈V a→B.mulVecLin z∈V (a+1))
    (hXV : ∀ a z,z∈V a→(diagonal x).mulVecLin z∈V (a+1))
    (hQ : ∀ a z,z∈V a→(diagonal x*B-B*diagonal x-B^2).mulVecLin z∈D (a+2))
    (T : ℕ) :
    ∃ φ : ℕ,φ≤2 ∧ (T-27)*φ≤(finrank K (D T)-finrank K (D 0))+(finrank K (V T)-finrank K (V 0)) ∧
      (φ=2 ∨ ∃ A C : Submodule K (ι→K),
        D 0≤A ∧ A≤D T ∧ V 0≤C ∧ C≤V T ∧ A≤C ∧
        (∀ z∈A,B.mulVecLin z∈A) ∧ (∀ z∈C,B.mulVecLin z∈C) ∧
        (∀ z∈A,(diagonal x).mulVecLin z∈C) ∧
        (∀ z∈C,(diagonal x*B-B*diagonal x-B^2).mulVecLin z∈A) ∧
        clockEscapeDimension (diagonal x).mulVecLin A+clockEscapeDimension (diagonal x).mulVecLin C=φ) := by
  let e := (Fintype.orderIsoFinOfCardEq ι rfl).symm
  let E := LinearEquiv.funCongrLeft K K e.symm.toEquiv
  let R := Matrix.reindexAlgEquiv K K e.toEquiv
  let y := fun j=>x (e.symm j)
  let b := R B
  let d := fun i=>(D i).map E.toLinearMap
  let v := fun i=>(V i).map E.toLinearMap
  have he (M : Matrix ι ι K) (w : ι→K) : (R M).mulVecLin (E w)=E (M.mulVecLin w) := by
    rw [show (R M).mulVecLin=E.toLinearMap.comp (M.mulVecLin.comp E.symm.toLinearMap)
      from reindex_mulVecLin_conjugate e.toEquiv M]
    change E (M.mulVecLin (E.symm (E w)))=_
    rw [E.symm_apply_apply]
  have hx : R (diagonal x)=diagonal y := Matrix.submatrix_diagonal_equiv _ _
  have hq : R (diagonal x*B-B*diagonal x-B^2)=diagonal y*b-b*diagonal y-b^2 := by
    rw [map_sub,map_sub,map_mul,map_mul,map_pow,hx]
  have hd : Monotone d := fun _ _ h=>Submodule.map_mono (hD h)
  have hv : Monotone v := fun _ _ h=>Submodule.map_mono (hV h)
  have hstep (W U : ℕ→Submodule K (ι→K)) (A : Matrix ι ι K) (m : ℕ)
      (h : ∀ a z,z∈W a→A.mulVecLin z∈U (a+m)) :
      ∀ a z,z∈(W a).map E.toLinearMap→(R A).mulVecLin z∈(U (a+m)).map E.toLinearMap := by
    rintro a _ ⟨w,hw,rfl⟩
    change (R A).mulVecLin (E w)∈_
    rw [he]
    exact Submodule.mem_map_of_mem (h a w hw)
  obtain ⟨φ,hφ,hpay,hpair⟩ := window_fee_bound d v y b (fun _ _ h=>htri (e.symm.strictMono h)) hd hv
    (fun i=>Submodule.map_mono (hDV i))
    (hstep D D B 1 hBD) (by rw [← hx]; exact hstep D D (diagonal x) 1 hXD)
    (hstep V V B 1 hBV) (by rw [← hx]; exact hstep V V (diagonal x) 1 hXV)
    (by rw [← hq]; exact hstep V D _ 2 hQ) T
  refine ⟨φ,hφ,?_,?_⟩
  · dsimp only [windowMarks,d,v] at hpay
    simpa only [LinearEquiv.finrank_map_eq] using hpay
  · rcases hpair with h|⟨A,C,hAl,hAu,hCl,hCu,hpair,hcost⟩
    · exact Or.inl h
    · right
      obtain ⟨hAC,hBA,hBC,hXA,hQC⟩ := hpair
      rw [← matrix_residual_linear] at hQC
      let A' := A.map E.symm.toLinearMap
      let C' := C.map E.symm.toLinearMap
      have hmem (U : Submodule K (Fin (Fintype.card ι)→K)) (z : ι→K) :
          z∈U.map E.symm.toLinearMap↔E z∈U := by
        constructor
        · rintro ⟨w,hw,rfl⟩
          change E (E.symm w)∈U
          rwa [E.apply_symm_apply]
        · intro h
          exact ⟨E z,h,E.symm_apply_apply z⟩
      have hlow (W : Submodule K (ι→K)) (U : Submodule K (Fin (Fintype.card ι)→K))
          (h : W.map E.toLinearMap≤U) : W≤U.map E.symm.toLinearMap := by
        intro z hz
        exact (hmem U z).mpr (h (Submodule.mem_map_of_mem hz))
      have hhigh (W : Submodule K (ι→K)) (U : Submodule K (Fin (Fintype.card ι)→K))
          (h : U≤W.map E.toLinearMap) : U.map E.symm.toLinearMap≤W := by
        intro z hz
        obtain ⟨w,hw,heq⟩ := h ((hmem U z).mp hz)
        rw [E.injective heq] at hw
        exact hw
      have htransport (M : Matrix ι ι K) (U W : Submodule K (Fin (Fintype.card ι)→K))
          (h : ∀ z∈U,(R M).mulVecLin z∈W) :
          ∀ z∈U.map E.symm.toLinearMap,M.mulVecLin z∈W.map E.symm.toLinearMap := by
        intro z hz
        apply (hmem W _).mpr
        rw [← he]
        exact h (E z) ((hmem U z).mp hz)
      refine ⟨A',C',hlow _ _ hAl,hhigh _ _ hAu,hlow _ _ hCl,hhigh _ _ hCu,
        Submodule.map_mono hAC,htransport B A A hBA,htransport B C C hBC,?_,?_,?_⟩
      · apply htransport
        rwa [hx]
      · apply htransport
        rwa [hq]
      · have hclock (z : Fin (Fintype.card ι)→K) :
            E.symm ((diagonal y).mulVecLin z)=(diagonal x).mulVecLin (E.symm z) := by
          apply E.injective
          rw [E.apply_symm_apply,← he,E.apply_symm_apply,hx]
        rw [clockEscapeDimension_equiv E.symm _ _ hclock A,clockEscapeDimension_equiv E.symm _ _ hclock C]
        exact hcost


/-- A paid local window cut out of an actual RK tableau.
It uses the actual principal primitive/clock and the actual physical
birth count over precisely the requested interval and grades. -/
theorem paidWord_section_window_fee {n p : ℕ} {A : Matrix (Fin n) (Fin n) K} {b : Fin n→K}
    (h : RKResearch.Certified.Graded.HasACWordOrder p A b) (hA : A.IsLowerTriangular)
    (a c g T : ℕ) (hac : a≤c) :
    let D := fun i=>sectionSpace (paidWordDefect A b p (g+i)) a c
    let V := fun i=>sectionSpace (acWordSpace A (g+i)) a c
    let B := intervalMatrix a c A
    let X := diagonal (fun i : intervalCoordinates a c n=>nodes A i.val)
    ∃ φ : ℕ,φ≤2 ∧ (T-27)*φ≤
      ∑ u∈Finset.range T,(((birthPositions (paidWordDefect A b p) (g+u)).filter (fun i=>a≤ i.val ∧ i.val < c)).card+
        ((birthPositions (acWordSpace A) (g+u)).filter (fun i=>a≤ i.val ∧ i.val < c)).card) ∧
      (φ=2 ∨ ∃ U W : Submodule K (intervalCoordinates a c n→K),
        D 0≤U ∧ U≤D T ∧ V 0≤W ∧ W≤V T ∧ U≤W ∧
        (∀ z∈U,B.mulVecLin z∈U) ∧ (∀ z∈W,B.mulVecLin z∈W) ∧
        (∀ z∈U,X.mulVecLin z∈W) ∧
        (∀ z∈W,(X*B-B*X-B^2).mulVecLin z∈U) ∧
        clockEscapeDimension X.mulVecLin U+clockEscapeDimension X.mulVecLin W=φ) := by
  let D := fun i=>sectionSpace (paidWordDefect A b p (g+i)) a c
  let V := fun i=>sectionSpace (acWordSpace A (g+i)) a c
  let B := intervalMatrix a c A
  let x := fun i : intervalCoordinates a c n=>nodes A i.val
  have hd : Monotone D := fun _ _ h=>sectionSpace_mono (paidWordDefect_mono (Nat.add_le_add_left h g)) a c
  have hv : Monotone V := fun _ _ h=>sectionSpace_mono (acWordSpace_mono A (Nat.add_le_add_left h g)) a c
  have hDX (i : ℕ) (z : intervalCoordinates a c n→K) (hz : z∈D i) :
      (diagonal x).mulVecLin z∈D (i+1) := by
    rw [← intervalMatrix_diag a c (nodes A)]
    exact sectionSpace_matrix_maps a c _ (diagonal_lower (nodes A)) _ _ (paidWordDefect_clock (g+i)) z hz
  have hVX (i : ℕ) (z : intervalCoordinates a c n→K) (hz : z∈V i) :
      (diagonal x).mulVecLin z∈V (i+1) := by
    rw [← intervalMatrix_diag a c (nodes A)]
    exact sectionSpace_matrix_maps a c _ (diagonal_lower (nodes A)) _ _ (by
      rw [clock_matrix_diag]; exact diag_acWordSpace A (g+i)) z hz
  have hDB (i : ℕ) (z : intervalCoordinates a c n→K) (hz : z∈D i) : B.mulVecLin z∈D (i+1) :=
    sectionSpace_matrix_maps a c A hA _ _ (paidWordDefect_primitive h (g+i)) z hz
  have hVB (i : ℕ) (z : intervalCoordinates a c n→K) (hz : z∈V i) : B.mulVecLin z∈V (i+1) :=
    sectionSpace_matrix_maps a c A hA _ _ (mat_acWordSpace A (g+i)) z hz
  have hQ (i : ℕ) (z : intervalCoordinates a c n→K) (hz : z∈V i) :
      (diagonal x*B-B*diagonal x-B^2).mulVecLin z∈D (i+2) := by
    rw [show B=intervalMatrix a c A from rfl,← intervalMatrix_residual a c (nodes A) A hA]
    exact sectionSpace_matrix_maps a c _ (((diagonal_lower (nodes A)).mul hA).sub
      (hA.mul (diagonal_lower (nodes A))) |>.sub (hA.pow 2)) _ _ (paidWordDefect_residual h (g+i)) z hz
  obtain ⟨φ,hφ,hfee,hpair⟩ := ordered_window_fee_bound D V x B
    (fun _ _ hij=>hA hij) hd hv (fun i=>sectionSpace_mono (paidWordDefect_le (g+i)) a c)
    hDB hDX hVB hVX hQ T
  refine ⟨φ,hφ,?_,hpair⟩
  rw [section_windowMarks_card_sum _ _ paidWordDefect_mono (fun _ _ h=>acWordSpace_mono A h) g T a c hac]
  exact hfee

end
end RKResearch.Certified.Graded.Chronological
