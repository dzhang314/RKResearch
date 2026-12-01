module
public import RKCert.ReviewedNative.ERKProfileCompression
public import RKCert.ReviewedNative.ERKUniform

@[expose] public section
namespace RKResearch.Certified.Graded

open RKResearch FiniteRootedTree
open scoped Matrix FiniteRootedTree

/-- The original physical sites strictly before i with literal zero
output weight, excluding the literal original origin. -/
noncomputable def originalInternalRawBefore {K : Type*} [Zero K] {s : ℕ}
    (b : Fin (s+1)→K) (i : Fin (s+1)) : Finset (Fin (s+1)) := by
  classical
  exact Finset.univ.filter (fun j=>j≠0 ∧ j < i ∧ b j=0)

variable {K : Type*} [Field K] [CharZero K] {s q : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K}

omit [CharZero K] in
private theorem origin_clock (strict : ∀ i j,i≤j → A i j=0) :
    nodes A 0=0 := by
  simp [nodes,Matrix.mulVec,dotProduct,fun j=>strict 0 j (Fin.zero_le j)]

/-- A genuine zero-clock clean row is an origin copy on all the
paid rooted inputs, not only the scalar clock powers. -/
private theorem clean_zero_clock_origin
    (strict : ∀ i j,i≤j → A i j=0) {j : Fin (s+1)}
    (clock : nodes A j=0) (clean : ∀ v∈zeroSpace A q,v j=0)
    (t : FiniteRootedTree) (ht : (t.order:ℕ)≤q) :
    Φ t A j=Φ t A 0 := by
  by_cases leaf : t=.leaf
  · subst t
    rfl
  let n := (t.order:ℕ)-1
  have one : 1≤(t.order:ℕ) := t.order.pos
  have eqOrder : t.order=(clockTree n).order := by
    apply PNat.eq
    rw [order_clockTree]
    dsimp [n]
    omega
  have nn : n≠0 := by
    intro z
    apply leaf
    apply (coe_order_eq_one_iff_leaf t).mp
    dsimp [n] at z
    omega
  have paid := clean _ (normDiff_mem A t (clockTree n) eqOrder (ht.trans (Nat.le_succ q)))
  rw [Pi.sub_apply,normTree_clockTree] at paid
  change normTree A t j-(nodes A j)^n=0 at paid
  rw [clock,zero_pow nn,sub_zero] at paid
  change ((t.forestFactorial:ℕ):K)*Φ t A j=0 at paid
  rw [Φ_origin_nonleaf strict t leaf]
  exact (mul_eq_zero.mp paid).resolve_left (Nat.cast_ne_zero.mpr t.forestFactorial.ne_zero)

/-- At the first original living nonzero-clock stage, normalize
the actual strict predecessor bank and merge only already equal
rooted profiles into original origin. Every internal raw stage is
kept as its own tag and the original origin is kept even if raw. -/
theorem clean_first_living_nonzero_order_on_original_raw_prefix
    (strict : ∀ i j,i≤j → A i j=0)
    (clean : ∀ j,b j≠0 → ∀ v∈zeroSpace A q,v j=0)
    {i : Fin (s+1)} (live : b i≠0) (clock : nodes A i≠0)
    (first : ∀ j < i,b j≠0 → nodes A j=0) :
    ∃ (B : Matrix (Fin ((originalInternalRawBefore b i).card+1))
        (Fin ((originalInternalRawBefore b i).card+1)) K)
      (w : Fin ((originalInternalRawBefore b i).card+1)→K),
      (∀ j k,j≤k → B j k=0) ∧ HasOrder q B w := by
  classical
  have h : i.val≤s+1 := i.isLt.le
  let inc := Fin.castLE h
  let tag (j : Fin i.val) : Fin (s+1) := if b (inc j)=0 then inc j else 0
  have before (j : Fin i.val) : inc j < i := j.isLt
  have shape (t : FiniteRootedTree) (ht : (t.order:ℕ)≤q) (j : Fin i.val) :
      Φ t A (inc j)=Φ t A (tag j) := by
    by_cases raw : b (inc j)=0
    · simp only [tag,ite_eq_left raw]
    · simp only [tag,ite_eq_right raw]
      exact clean_zero_clock_origin strict (first _ (before j) raw) (clean _ raw) t ht
  have same (j k : Fin i.val) (e : tag j=tag k) (t : FiniteRootedTree)
      (ht : (t.order:ℕ)≤q) : Φ t A (inc j)=Φ t A (inc k) :=
    (shape t ht j).trans ((congrArg (Φ t A) e).trans (shape t ht k).symm)
  let a := (nodes A i)⁻¹
  let P := a • prefixMatrix A h
  let w (j : Fin i.val) := a*A i (inc j)
  have hp : HasOrder q P w := exact_receiver_prefix_order strict i q clock (clean i live)
  have hs (j k : Fin i.val) (jk : j≤k) : P j k=0 := by
    change a*(prefixMatrix A h) j k=0
    rw [prefix_strict_lower strict h j k jk,mul_zero]
  have fmt (j k : Fin i.val) (e : tag j=tag k) (t : FiniteRootedTree) (ht : (t.order:ℕ)≤q) :
      Φ t P j=Φ t P k := by
    simp only [P,Φ_smul,Φ_prefix strict,Pi.smul_apply,smul_eq_mul,prefixRestrict_apply]
    rw [same j k e t ht]
  obtain ⟨B,u,strictB,orderB⟩ := explicit_order_on_first_profiles tag hs hp fmt
  have ni : i≠0 := by
    rintro rfl
    exact clock (origin_clock strict)
  have pos : 0 < i.val := Nat.pos_of_ne_zero (fun ex=>ni (Fin.ext ex))
  let j0 : Fin i.val := ⟨0,pos⟩
  have jtag : tag j0=0 := by
    have jval : inc j0=0 := Fin.ext rfl
    simp [tag,jval]
  have cover : Finset.univ.image tag = insert 0 (originalInternalRawBefore b i) := by
    apply Finset.Subset.antisymm
    · intro z hz
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
      by_cases raw : b (inc j)=0
      · rw [show tag j=inc j by simp only [tag,ite_eq_left raw]]
        by_cases atOrig : inc j=0
        · exact Finset.mem_insert.mpr (Or.inl atOrig)
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _,atOrig,before j,raw⟩))
      · rw [show tag j=0 by simp only [tag,ite_eq_right raw]]
        exact Finset.mem_insert_self ..
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact Finset.mem_image.mpr ⟨j0,Finset.mem_univ _,jtag⟩
      · obtain ⟨_,_,lt,raw⟩ := Finset.mem_filter.mp hz
        let j : Fin i.val := ⟨z.val,lt⟩
        have jval : inc j=z := Fin.ext rfl
        exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,by simp [tag,jval,raw]⟩
  have absent : 0∉originalInternalRawBefore b i := by simp [originalInternalRawBefore]
  have count : (Finset.univ.image tag).card=(originalInternalRawBefore b i).card+1 := by
    rw [cover,Finset.card_insert_of_notMem absent]
  exact count ▸ ⟨B,u,strictB,orderB⟩

/-- The first nonzero original living stage costs the ordinary
uniform stage floor in earlier original raw coordinates, plus
one for genuine physical origin. -/
theorem clean_first_living_nonzero_raw_prefix_floor
    (strict : ∀ i j,i≤j → A i j=0)
    (clean : ∀ j,b j≠0 → ∀ v∈zeroSpace A q,v j=0)
    {i : Fin (s+1)} (live : b i≠0) (clock : nodes A i≠0)
    (first : ∀ j < i,b j≠0 → nodes A j=0) :
    erkUniformFloor q≤(originalInternalRawBefore b i).card+1 := by
  obtain ⟨B,w,sB,ho⟩ := clean_first_living_nonzero_order_on_original_raw_prefix
    strict clean live clock first
  exact ho.erk_uniform_floor_le_stages sB

#print axioms clean_first_living_nonzero_order_on_original_raw_prefix
#print axioms clean_first_living_nonzero_raw_prefix_floor

end RKResearch.Certified.Graded
end
