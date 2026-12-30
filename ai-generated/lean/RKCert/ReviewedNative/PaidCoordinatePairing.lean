module
public import RKCert.ReviewedNative.PairedOperatorHull
public import RKCert.ReviewedNative.SplitCoordinateAlgebra

@[expose] public section
namespace RKResearch.Certified.FilteredStump

open RKResearch FiniteRootedTree TreeStumpMinimal PrescribedTreeStump
open scoped Classical Matrix BigOperators
open Module
noncomputable section
variable {K ι : Type*} [Field K] [Fintype ι]

/-- Products of paid multipliers cost the sum of their grades. -/
theorem treeSpace_finset_prod {α : Type*} (A : Matrix ι ι K)
    (T : Finset α) (g : α→ℕ) (w : α→ι→K)
    (hw : ∀ a∈T,w a∈Graded.treeSpace A (g a)) :
    (∏ a∈T,w a)∈Graded.treeSpace A (∑ a∈T,g a) := by
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,Finset.sum_empty]
    exact Graded.Φ_mem_treeSpace A .leaf (by decide)
  | @insert a T hnot ih =>
    simp only [Finset.prod_insert hnot,Finset.sum_insert hnot]
    exact Graded.treeSpace_mul (hw a (Finset.mem_insert_self _ _))
      (ih (fun b hb=>hw b (Finset.mem_insert_of_mem hb)))

/-- A paid multiplier may be inserted between any defect vector and
any stump functional, not just between literal trees. -/
theorem paid_multiplier_pairing_zero
    {A : Matrix ι ι K} {b : ι→K} {p j k d : ℕ}
    (ho : HasOrder p A b) (hpay : j+k+d+1≤p)
    {v w : ι→K} (hv : v∈Graded.zeroSpace A j) (hw : w∈Graded.treeSpace A d)
    {f : (ι→K)→ₗ[K] K} (hf : f∈stumpSpace (Graded.mat A) (Graded.row b) k) :
    f (w*v)=0 := by
  have h := homogeneousDefects_le_coannihilator (Graded.mat A) (Graded.row b)
    (p:=p) (j:=j+d) (k:=k) (by
      intro t ht
      rw [algebraWeight_matrix,Graded.row_apply]
      exact ho t ht) (by omega)
  rw [homogeneousDefects_matrix_eq] at h
  rw [mul_comm]
  exact (Submodule.mem_dualCoannihilator _).mp (h
    (Graded.zeroSpace_mul_treeSpace ho (by omega) hv hw)) _ hf

/-- A mask constant one on the selected coordinates and zero elsewhere. -/
def coordinateMask (S : Set ι) : ι→K := fun i=>if i∈S then 1 else 0

/-- Exact block-local rank budget after paying for the mask.
The two restrictions are the usual coordinate restriction and the
dual of extension by zero; they use no fitted linear functional. -/
theorem paid_mask_rank_bound
    {A : Matrix ι ι K} {b : ι→K} {p j k d : ℕ}
    (ho : HasOrder p A b) (hpay : j+k+d+1≤p)
    (S : Set ι) (hmask : coordinateMask (K:=K) S∈Graded.treeSpace A d) :
    finrank K ((Graded.zeroSpace A j).map (SplitCoordinateAlgebra.restrictCoordinates (K:=K) S).toLinearMap) +
      finrank K ((stumpSpace (Graded.mat A) (Graded.row b) k).map
        (extendByZero (K:=K) S).dualMap) ≤ Fintype.card S := by
  let R := (SplitCoordinateAlgebra.restrictCoordinates (K:=K) S).toLinearMap
  let E := extendByZero (K:=K) S
  let U := (Graded.zeroSpace A j).map R
  let W := (stumpSpace (Graded.mat A) (Graded.row b) k).map E.dualMap
  have h : U≤W.dualCoannihilator := by
    rintro _ ⟨v,hv,rfl⟩
    apply (Submodule.mem_dualCoannihilator _).mpr
    rintro _ ⟨f,hf,rfl⟩
    change f (E (R v))=0
    have he : E (R v)=coordinateMask S*v := by
      funext i
      by_cases hi : i∈S <;> simp [E,R,extendByZero,SplitCoordinateAlgebra.restrictCoordinates,coordinateMask,hi] <;> rfl
    rw [he]
    exact paid_multiplier_pairing_zero ho hpay hv hmask hf
  have hr := Submodule.finrank_mono h
  have hs := Subspace.finrank_add_finrank_dualCoannihilator_eq W
  change finrank K U+finrank K W≤Fintype.card S
  rw [Module.finrank_fintype_fun_eq_card] at hs
  omega

/-- The indicator of a block can be synthesized using any family of
paid columns that are constant on the block and separate all outsiders
from it. Each factor can eliminate many outsiders simultaneously. -/
theorem coordinateMask_mem_treeSpace_of_factors
    {α : Type*} (A : Matrix ι ι K) (S : Set ι)
    (T : Finset α) (g : α→ℕ) (w : α→ι→K) (a : α→K)
    (hw : ∀ l∈T,w l∈Graded.treeSpace A (g l))
    (hn : ∀ l∈T,a l≠0)
    (hon : ∀ i∈S,∀ l∈T,w l i=a l)
    (hoff : ∀ i∉S,∃ l∈T,w l i=0) :
    coordinateMask (K:=K) S∈Graded.treeSpace A (∑ l∈T,g l) := by
  let u : α→ι→K := fun l=>(a l)⁻¹ • w l
  have h := treeSpace_finset_prod A T g u (fun l hl=>(Graded.treeSpace A (g l)).smul_mem _ (hw l hl))
  have he : (∏ l∈T,u l)=coordinateMask S := by
    funext i
    rw [Finset.prod_apply]
    by_cases hi : i∈S
    · rw [coordinateMask,if_pos hi]
      apply Finset.prod_eq_one
      intro l hl
      simp [u,hon i hi l hl,hn l hl]
    · rw [coordinateMask,if_neg hi]
      obtain ⟨l,hl,hz⟩ := hoff i hi
      exact Finset.prod_eq_zero hl (by simp [u,hz])
  rwa [he] at h

/-- Express a linear functional by its coordinate coefficients.
A single target coordinate is isolated only relative to the overlap
of the two vectors, not relative to every physical stage. -/
theorem paid_overlap_coordinate_zero
    {A : Matrix ι ι K} {b : ι→K} {p j k d : ℕ}
    (ho : HasOrder p A b) (hpay : j+k+d+1≤p)
    {v w : ι→K} (hv : v∈Graded.zeroSpace A j) (hw : w∈Graded.treeSpace A d)
    {f : (ι→K)→ₗ[K] K} (hf : f∈stumpSpace (Graded.mat A) (Graded.row b) k)
    (i : ι) (hwi : w i≠0)
    (hother : ∀ l≠i,w l=0 ∨ v l=0 ∨ f (Pi.single l 1)=0) :
    v i * f (Pi.single i 1)=0 := by
  have h := paid_multiplier_pairing_zero ho hpay hv hw hf
  have hsum : w*v=∑ l,(w l*v l) • (Pi.single l 1 : ι→K) := by
    funext t
    rw [Finset.sum_apply,Finset.sum_eq_single t]
    · simp
    · intro l _ hl; simp [hl.symm]
    · simp
  rw [hsum,map_sum,Finset.sum_eq_single i] at h
  · simp only [map_smul,smul_eq_mul] at h
    exact (mul_eq_zero.mp (by simpa only [mul_assoc] using h :
      w i*(v i*f (Pi.single i 1))=0)).resolve_left hwi
  · intro l _ hne
    rcases hother l hne with z|z|z <;> simp [map_smul,smul_eq_mul,z]
  · simp

/-- A group of separating multipliers can isolate a nonzero pairing
coefficient if their total cost is within order. No global separation,
distinct-clock assumption, or full rank of the dual hull is needed. -/
theorem paid_overlap_factors_zero
    {α : Type*} {A : Matrix ι ι K} {b : ι→K} {p j k : ℕ}
    (ho : HasOrder p A b)
    (T : Finset α) (g : α→ℕ) (w : α→ι→K)
    (hpay : j+k+(∑ l∈T,g l)+1≤p)
    (hw : ∀ l∈T,w l∈Graded.treeSpace A (g l))
    {v : ι→K} (hv : v∈Graded.zeroSpace A j)
    {f : (ι→K)→ₗ[K] K} (hf : f∈stumpSpace (Graded.mat A) (Graded.row b) k)
    (i : ι) (hi : ∀ l∈T,w l i≠0)
    (hother : ∀ t≠i,v t≠0 → f (Pi.single t 1)≠0 → ∃ l∈T,w l t=0) :
    v i*f (Pi.single i 1)=0 := by
  apply paid_overlap_coordinate_zero ho hpay hv (treeSpace_finset_prod A T g w hw) hf i
  · rw [Finset.prod_apply]
    exact Finset.prod_ne_zero_iff.mpr hi
  · intro t ht
    by_cases hv' : v t=0
    · exact Or.inr (Or.inl hv')
    by_cases hf' : f (Pi.single t 1)=0
    · exact Or.inr (Or.inr hf')
    obtain ⟨l,hl,hz⟩ := hother t ht hv' hf'
    left
    rw [Finset.prod_apply]
    exact Finset.prod_eq_zero hl hz

/-- The clock indicator costs at most one less than the number of
distinct abscissae. Its cost is independent of the multiplicity of
the selected clock. -/
theorem clockMask_mem_treeSpace (A : Matrix ι ι K) (x : K)
    (hx : x∈Finset.univ.image (Graded.nodes A)) :
    coordinateMask (K:=K) {i | Graded.nodes A i=x} ∈
      Graded.treeSpace A ((Finset.univ.image (Graded.nodes A)).card-1) := by
  let T := (Finset.univ.image (Graded.nodes A)).erase x
  let w : K→ι→K := fun z=>Graded.nodes A-z • (1:ι→K)
  have hw (z : K) (_ : z∈T) : w z∈Graded.treeSpace A 1 := by
    apply (Graded.treeSpace A 1).sub_mem
    · simpa only [Φ,one_mul] using Graded.Φ_mem_treeSpace A (.leaf ◂ .leaf) (j:=1) (by decide)
    · exact (Graded.treeSpace A 1).smul_mem _ (Graded.Φ_mem_treeSpace A .leaf (by decide))
  have h := coordinateMask_mem_treeSpace_of_factors A {i | Graded.nodes A i=x}
    T (fun _=>1) w (fun z=>x-z) hw
    (by intro z hz; exact sub_ne_zero.mpr ((Finset.mem_erase.mp hz).1.symm))
    (by intro i hi z hz; change Graded.nodes A i=x at hi; simp [w,hi])
    (by
      intro i hi
      refine ⟨Graded.nodes A i,Finset.mem_erase.mpr ⟨hi,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,?_⟩
      simp [w])
  simpa only [Finset.sum_const,Nat.nsmul_eq_mul,mul_one,T,Finset.card_erase_of_mem hx] using h

/-- A repeated-clock block of multiplicity r has its own rank budget r
when the order pays for isolating that clock; ranks on other blocks
cannot compensate for a violation. -/
theorem clock_block_rank_bound
    {A : Matrix ι ι K} {b : ι→K} {p j k : ℕ}
    (ho : HasOrder p A b) (hpay : j+k+(Finset.univ.image (Graded.nodes A)).card≤p)
    (x : K) (hx : x∈Finset.univ.image (Graded.nodes A)) :
    let S : Set ι := {i | Graded.nodes A i=x}
    finrank K ((Graded.zeroSpace A j).map (SplitCoordinateAlgebra.restrictCoordinates (K:=K) S).toLinearMap) +
      finrank K ((stumpSpace (Graded.mat A) (Graded.row b) k).map
        (extendByZero (K:=K) S).dualMap) ≤ Fintype.card S := by
  have hc := Finset.card_pos.mpr ⟨x,hx⟩
  exact paid_mask_rank_bound ho (by omega) _ (clockMask_mem_treeSpace A x hx)

/-- Cardinality of the actual overlap support of a defect and stump row. -/
def pairingSupport (v : ι→K) (f : (ι→K)→ₗ[K] K) : Finset ι :=
  Finset.univ.filter fun i=>v i≠0 ∧ f (Pi.single i 1)≠0

/-- Only the support of the product matters for separation. If one
nonzero coordinate of that product can be separated from all its
competitors using tree weights of grades at most d, its support must
be too large to annihilate under the paid interpolation cost. -/
theorem pairingSupport_cost_obstruction
    {A : Matrix ι ι K} {b : ι→K} {p j k d : ℕ}
    (ho : HasOrder p A b)
    {v : ι→K} (hv : v∈Graded.zeroSpace A j)
    {f : (ι→K)→ₗ[K] K} (hf : f∈stumpSpace (Graded.mat A) (Graded.row b) k)
    (i : ι) (hi : i∈pairingSupport v f)
    (hsep : ∀ l∈(pairingSupport v f).erase i,∃ t : FiniteRootedTree,
      t.order.val≤d+1 ∧ Φ t A i≠Φ t A l) :
    p < j+k+((pairingSupport v f).card-1)*d+1 := by
  by_contra! hp
  let T := (pairingSupport v f).erase i
  have pick (l : ι) : ∃ w : ι→K, w∈Graded.treeSpace A d ∧ w i≠0 ∧ (l∈T → w l=0) := by
    by_cases hl : l∈T
    · obtain ⟨t,ht,hne⟩ := hsep l hl
      refine ⟨Φ t A - Φ t A l • (1:ι→K), ?_,?_,?_⟩
      · exact (Graded.treeSpace A d).sub_mem (Graded.Φ_mem_treeSpace A t ht)
          ((Graded.treeSpace A d).smul_mem _ (Graded.Φ_mem_treeSpace A .leaf (by simp only [order,PNat.one_coe]; omega)))
      · simpa [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] using sub_ne_zero.mpr hne
      · intro _; simp
    · exact ⟨1,Graded.Φ_mem_treeSpace A .leaf (by simp only [order,PNat.one_coe]; omega),one_ne_zero,fun h=>(hl h).elim⟩
  choose w hw using pick
  have hc : (∑ l∈T,d)=((pairingSupport v f).card-1)*d := by
    simp [T,Finset.card_erase_of_mem hi]
  have h := paid_overlap_factors_zero ho T (fun _=>d) w (by rw [hc];exact hp)
    (fun l _=>(hw l).1) hv hf i (fun l _=>(hw l).2.1)
    (by
      intro l hli hvl hfl
      have hl : l∈T := Finset.mem_erase.mpr ⟨hli,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hvl,hfl⟩⟩
      exact ⟨l,hl,(hw l).2.2 hl⟩)
  have hn := (Finset.mem_filter.mp hi).2
  exact (mul_ne_zero hn.1 hn.2) h

/-- Distinct clocks need only distinguish coordinates where the pairing
product is nonzero. At order p, a nonzero such product must occupy at
least p-j-k+1 coordinates, with no condition on the remaining clocks. -/
theorem pairingSupport_distinct_clock_bound
    {A : Matrix ι ι K} {b : ι→K} {p j k : ℕ}
    (ho : HasOrder p A b) (hpay : j+k≤p)
    {v : ι→K} (hv : v∈Graded.zeroSpace A j)
    {f : (ι→K)→ₗ[K] K} (hf : f∈stumpSpace (Graded.mat A) (Graded.row b) k)
    (i : ι) (hi : i∈pairingSupport v f)
    (hsep : ∀ l∈(pairingSupport v f).erase i,Graded.nodes A i≠Graded.nodes A l) :
    p-j-k+1≤(pairingSupport v f).card := by
  have h := pairingSupport_cost_obstruction (d:=1) ho hv hf i hi (by
    intro l hl
    exact ⟨.leaf ◂ .leaf,by decide,by simpa [Φ,Graded.nodes] using hsep l hl⟩)
  have hc := Finset.card_pos.mpr ⟨i,hi⟩
  simp only [Nat.mul_one] at h
  omega

theorem mem_pairingSupport_row (v b : ι→K) (i : ι) :
    i∈pairingSupport v (Graded.row b) ↔ v i≠0 ∧ b i≠0 := by
  have he : Graded.row b (Pi.single i 1)=b i := by
    rw [Graded.row_apply,dotProduct,Finset.sum_eq_single i]
    · simp
    · intro l _ hl; simp [hl]
    · simp
  simp only [pairingSupport,Finset.mem_filter,Finset.mem_univ,true_and,he]

/-- If every nonzero second-stage defect carries a nonzero output
weight and distinct clocks on its support, at least p-1 stages
themselves must have nonzero defect (not merely descendants).
This excludes high stage-order sparsity in that class of tableaux. -/
theorem explicit_c2_support_bound
    {s p : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}
    (ho : HasOrder p A b) (hp : 2≤p) (ha : ∀ i l,i≤l→A i l=0)
    (hb : ∀ i,monomialStageDefect A 1 i≠0→b i≠0)
    (hsep : ∀ i l,i≠l→monomialStageDefect A 1 i≠0→monomialStageDefect A 1 l≠0→
      Graded.nodes A i≠Graded.nodes A l) :
    p-1≤(Finset.univ.filter fun i=>monomialStageDefect A 1 i≠0).card := by
  classical
  let q := monomialStageDefect A 1
  have hn : q≠0 := by
    intro hz
    apply c2_nonzero_of_explicit_order_two ho hp ha
    apply sub_eq_zero.mp
    funext i
    simpa [q,monomialStageDefect,Graded.nodes,Graded.mat_apply] using congrFun hz i
  obtain ⟨i,hi⟩ : ∃ i,q i≠0 := by
    by_contra! he
    exact hn (funext he)
  let f := Graded.row b
  have hf : f∈stumpSpace (Graded.mat A) (Graded.row b) 0 :=
    read_mem_stumpSpace _ _ .hole (by decide)
  have hmem : i∈pairingSupport q f := (mem_pairingSupport_row q b i).mpr ⟨hi,hb i hi⟩
  have h := pairingSupport_distinct_clock_bound ho (j:=2) (k:=0) (by omega)
    (Graded.monomialStageDefect_mem A 1) hf i hmem (by
      intro l hl
      have hli : l≠i ∧ l∈pairingSupport q f := @Finset.mem_erase (Fin s) (Classical.decEq _) _ _ _ |>.mp hl
      exact hsep i l hli.1.symm hi ((mem_pairingSupport_row q b l).mp hli.2).1)
  have hs : pairingSupport q f = Finset.univ.filter fun i=>q i≠0 := by
    ext l
    rw [mem_pairingSupport_row]
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨And.left,fun h=>⟨h,hb l h⟩⟩
  rw [hs] at h
  change p-1≤(Finset.univ.filter fun i=>q i≠0).card
  omega

end
end RKResearch.Certified.FilteredStump
