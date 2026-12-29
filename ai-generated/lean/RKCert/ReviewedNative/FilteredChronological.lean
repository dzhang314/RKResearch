module
public import RKCert.ReviewedNative.FilteredStump

@[expose] public section
namespace RKResearch.Certified.FilteredChronological
open RKResearch FiniteRootedTree DiagonalTreeShift FilteredShift FilteredStump
open RKResearch.Certified.Graded TreeStumpMinimal PrescribedTreeStump
open scoped FiniteRootedTree Matrix BigOperators Classical
noncomputable section

variable {K : Type*} [Field K]

/-- A succession of formal linear operations, not necessarily identical
at different step indices. -/
def iterate (F : ℕ→TreeCombination K→TreeCombination K) (z : TreeCombination K) :
    ℕ→TreeCombination K
  | 0 => z
  | n+1 => F n (iterate F z n)

theorem iterate_mem (F : ℕ→TreeCombination K→TreeCombination K)
    (z : TreeCombination K) (G cost : ℕ) (hz : z∈low K G)
    (hF : ∀ n m x,x∈low K m → F n x∈low K (m+cost)) (n : ℕ) :
    iterate F z n∈low K (G+n*cost) := by
  induction n with
  | zero => simpa [iterate] using hz
  | succ n ih =>
    rw [iterate,Nat.succ_mul,←Nat.add_assoc]
    exact hF n _ _ ih

/-- The first n chronological stage coordinates of the vector vanish. -/
def vanishesBefore {s : ℕ} (v : Fin s→K) (n : ℕ) : Prop :=
  ∀ i : Fin s,i.val<n → v i=0

theorem iterate_vanishes {s : ℕ} (A : Matrix (Fin s) (Fin s) K)
    (F : ℕ→TreeCombination K→TreeCombination K) (z : TreeCombination K)
    (hF : ∀ n x,vanishesBefore (algebraLift (mat A) x) n →
      vanishesBefore (algebraLift (mat A) (F n x)) (n+1)) (n : ℕ) :
    vanishesBefore (algebraLift (mat A) (iterate F z n)) n := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih => exact hF n _ ih

/-- The shared chronological obstruction: a cheaply expressible
operation that advances the zero prefix in a candidate tableau but
does not annihilate the reference element forces linearly many stages. -/
theorem chronological_obstruction {B : Type*} [CommRing B] [Algebra K B]
    (D : B→ₗ[K] B) (out : B→ₗ[K] K) {s : ℕ}
    (A : Matrix (Fin s) (Fin s) K) (b : Fin s→K) (p G cost H : ℕ)
    (F : ℕ→TreeCombination K→TreeCombination K) (z : TreeCombination K)
    (hprefix : ∀ t,t.order.val≤p → out (algebraWeight D t)=b ⬝ᵥΦ t A)
    (hobs : ∀ v:B,v≠0 → ∃ C : Stump,stumpCost C≤H ∧ algebraRead D out C v≠0)
    (hz : z∈low K G)
    (hgrade : ∀ n m x,x∈low K m → F n x∈low K (m+cost))
    (hvan : ∀ n x,vanishesBefore (algebraLift (mat A) x) n →
      vanishesBefore (algebraLift (mat A) (F n x)) (n+1))
    (hne : algebraLift D (iterate F z s)≠0) :
    p<G+s*cost+H+1 := by
  obtain ⟨C,hC,hr⟩:=hobs _ hne
  have hmem := iterate_mem F z G cost hz hgrade s
  have hv := iterate_vanishes A F z hvan s
  have ha : algebraLift (mat A) (iterate F z s)=0 := by
    funext i
    exact hv i i.isLt
  have hp : ∀ t,t.order.val≤p → out (algebraWeight D t)=row b (algebraWeight (mat A) t) := by
    intro t ht
    rw [algebraWeight_matrix,row_apply]
    exact hprefix t ht
  by_contra hn
  apply hr
  exact annihilator_of_prefix D out (mat A) (row b) p hp C hmem (by omega) ha

/-- Multiply by the target weight combination after commuting extension
with multiplication by the source combination. -/
def edgeApply (target source x : TreeCombination K) : TreeCombination K :=
  join K target (unary K (join K source x)-join K source (unary K x))

theorem edgeApply_mem {G m : ℕ} {target source x : TreeCombination K}
    (ht : target∈low K G) (hs : source∈low K G) (hx : x∈low K m) :
    edgeApply target source x∈low K (m+(2*G+1)) := by
  have h1 := unary_mem K (join_mem K hs hx)
  have h2 := join_mem K hs (unary_mem K hx)
  have h3 : join K source (unary K x)∈low K (G+m+1) := by
    simpa only [Nat.add_assoc] using h2
  have h4 := join_mem K ht (Submodule.sub_mem _ h1 h3)
  have he : G+(G+m+1)=m+(2*G+1) := by omega
  rwa [he] at h4

theorem algebraLift_edgeApply {B : Type*} [CommRing B] [Algebra K B]
    (D : B→ₗ[K] B) (target source x : TreeCombination K) :
    algebraLift D (edgeApply target source x)=
      algebraLift D target *
        (D (algebraLift D source * algebraLift D x)-algebraLift D source * D (algebraLift D x)) := by
  simp [edgeApply,algebraLift_join,algebraLift_unary,mul_sub]

/-- The commutator of lower-triangular extension with any coordinate
multiplication advances chronological vanishing by one. -/
theorem commutator_vanishes {s : ℕ} (A : Matrix (Fin s) (Fin s) K)
    (hA : ∀ i j,i<j → A i j=0) (u v : Fin s→K) {n : ℕ}
    (hv : vanishesBefore v n) :
    vanishesBefore (A*ᵥ(u*v)-u*(A*ᵥv)) (n+1) := by
  intro i hi
  change (∑ j,A i j*(u j*v j))-u i*(∑ j,A i j*v j)=0
  rw [Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro j _
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hA i j hij]
  · ring
  · have hz := hv j (by have := hji; change j.val < i.val at this; omega)
    simp [hz]

theorem edgeApply_vanishes {s : ℕ} (A : Matrix (Fin s) (Fin s) K)
    (hA : ∀ i j,i<j → A i j=0) (target source x : TreeCombination K) {n : ℕ}
    (hx : vanishesBefore (algebraLift (mat A) x) n) :
    vanishesBefore (algebraLift (mat A) (edgeApply target source x)) (n+1) := by
  rw [algebraLift_edgeApply]
  intro i hi
  change algebraLift (mat A) target i *
    (A*ᵥ(algebraLift (mat A) source*algebraLift (mat A) x)-
      algebraLift (mat A) source*(A*ᵥalgebraLift (mat A) x)) i=0
  rw [commutator_vanishes A hA _ _ hx i hi,mul_zero]

/-- The edge operator on a split reference algebra isolates one
off-diagonal matrix entry, even when the candidate representations
do not satisfy the idempotent equations. -/
theorem split_edgeApply {κ : Type*} [Fintype κ]
    (D : Matrix κ κ K) (e : κ→TreeCombination K)
    (he : ∀ i,algebraLift (mat D) (e i)=Pi.single i 1)
    (i j : κ) (hij : i≠j) (x : TreeCombination K) (a : K)
    (hx : algebraLift (mat D) x=Pi.single j a) :
    algebraLift (mat D) (edgeApply (e i) (e j) x)=Pi.single i (D i j*a) := by
  rw [algebraLift_edgeApply,he,he,hx,mat_apply,mat_apply]
  have hs : (Pi.single j 1 : κ→K)*Pi.single j a=Pi.single j a := by
    funext k
    by_cases hk : k=j <;> simp [hk,Pi.single_eq_of_ne]
  rw [hs,Matrix.mulVec_single]
  funext k
  by_cases hk : k=i
  · subst k
    simp [Pi.single_eq_of_ne hij,mul_comm]
  · simp [Pi.single_eq_of_ne hk]

/-- Following an infinite off-diagonal walk in the reference dependency
graph uses only bounded-cost edge operations and never yields zero. -/
theorem split_walk_nonzero {κ : Type*} [Fintype κ]
    (D : Matrix κ κ K) (e : κ→TreeCombination K)
    (he : ∀ i,algebraLift (mat D) (e i)=Pi.single i 1)
    (v : ℕ→κ) (hstep : ∀ n,v (n+1)≠v n ∧ D (v (n+1)) (v n)≠0) (n : ℕ) :
    ∃ a : K,a≠0 ∧
      algebraLift (mat D) (iterate (fun n=>edgeApply (e (v (n+1))) (e (v n))) (e (v 0)) n)
        =Pi.single (v n) a := by
  induction n with
  | zero => exact ⟨1,one_ne_zero,he _⟩
  | succ n ih =>
    obtain ⟨a,ha,hx⟩:=ih
    refine ⟨D (v (n+1)) (v n)*a,mul_ne_zero (hstep n).2 ha,?_⟩
    rw [iterate]
    exact split_edgeApply D e he _ _ (hstep n).1 _ a hx

/-- A directed cycle of nonzero off-diagonal entries in a split
reference model forces linear width growth for every DIRK prefix. -/
theorem split_walk_stage_bound {κ : Type*} [Fintype κ] {s : ℕ}
    (D : Matrix κ κ K) (out : κ→K) (A : Matrix (Fin s) (Fin s) K) (b : Fin s→K)
    (p G H : ℕ) (hA : ∀ i j,i<j → A i j=0)
    (hprefix : ∀ t,t.order.val≤p → out ⬝ᵥΦ t D=b ⬝ᵥΦ t A)
    (hobs : ∀ v:κ→K,v≠0 → ∃ C : Stump,stumpCost C≤H ∧ algebraRead (mat D) (row out) C v≠0)
    (e : κ→TreeCombination K) (he : ∀ i,algebraLift (mat D) (e i)=Pi.single i 1)
    (hgrade : ∀ i,e i∈low K G)
    (v : ℕ→κ) (hstep : ∀ n,v (n+1)≠v n ∧ D (v (n+1)) (v n)≠0) :
    p<G+s*(2*G+1)+H+1 := by
  let F := fun n=>edgeApply (e (v (n+1))) (e (v n))
  have hnon : algebraLift (mat D) (iterate F (e (v 0)) s)≠0 := by
    obtain ⟨a,ha,hx⟩:=split_walk_nonzero D e he v hstep s
    change algebraLift (mat D) (iterate F (e (v 0)) s)=Pi.single (v s) a at hx
    rw [hx]
    intro hz
    apply ha
    simpa using congrFun hz (v s)
  apply chronological_obstruction (mat D) (row out) A b p G (2*G+1) H F (e (v 0)) ?_ hobs
    (hgrade _) (fun n m x hx=>edgeApply_mem (hgrade _) (hgrade _) hx)
    (fun n x hx=>edgeApply_vanishes A hA _ _ x hx) hnon
  intro t ht
  rw [algebraWeight_matrix,row_apply]
  exact hprefix t ht


/-- A finite cyclic sequence gives the required infinite walk by
repeating its edges. -/
theorem periodic_walk {κ : Type*} {m : ℕ} (hm : 0<m)
    (v : Fin m→κ) (D : Matrix κ κ K)
    (h : ∀ i : Fin m,
      v ⟨(i.val+1)%m,Nat.mod_lt _ hm⟩≠v i ∧
      D (v ⟨(i.val+1)%m,Nat.mod_lt _ hm⟩) (v i)≠0) :
    ∃ w : ℕ→κ,∀ n,w (n+1)≠w n ∧ D (w (n+1)) (w n)≠0 := by
  let w := fun n=>v ⟨n%m,Nat.mod_lt _ hm⟩
  refine ⟨w,fun n=>?_⟩
  have hh := h ⟨n%m,Nat.mod_lt _ hm⟩
  have he : (n%m+1)%m=(n+1)%m := by simp [Nat.add_mod]
  simpa only [w,he] using hh

/-- Subtract the prescribed diagonal before multiplying by a weight
combination. This is cheaper than an off-diagonal edge operator. -/
def diagonalApply (e : TreeCombination K) (a : K) (x : TreeCombination K) : TreeCombination K :=
  join K e (unary K x-a • x)

theorem diagonalApply_mem {G m : ℕ} {e x : TreeCombination K}
    (he : e∈low K G) (hx : x∈low K m) (a : K) :
    diagonalApply e a x∈low K (m+(G+1)) := by
  have h1 := unary_mem K hx
  have h2 : a • x∈low K (m+1) :=
    low_mono K (Nat.le_succ m) (Submodule.smul_mem _ _ hx)
  have h3 := join_mem K he (Submodule.sub_mem _ h1 h2)
  simpa only [diagonalApply,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h3

theorem algebraLift_diagonalApply {B : Type*} [CommRing B] [Algebra K B]
    (D : B→ₗ[K] B) (e : TreeCombination K) (a : K) (x : TreeCombination K) :
    algebraLift D (diagonalApply e a x)=
      algebraLift D e*(D (algebraLift D x)-a • algebraLift D x) := by
  simp [diagonalApply,algebraLift_join,algebraLift_unary,mul_sub]

theorem shifted_vanishes {s : ℕ} (A : Matrix (Fin s) (Fin s) K)
    (hA : ∀ i j,i<j → A i j=0) (a : K) (hd : ∀ i,A i i=a)
    (x : Fin s→K) {n : ℕ} (hx : vanishesBefore x n) :
    vanishesBefore (A*ᵥx-a • x) (n+1) := by
  intro i hi
  change (∑ j,A i j*x j)-a*x i=0
  rw [Finset.sum_eq_single i]
  · rw [hd,sub_self]
  · intro j _ hj
    rcases lt_trichotomy i j with hij | h | hji
    · simp [hA i j hij]
    · exact (hj h.symm).elim
    · have hz:=hx j (by change j.val < i.val at hji; omega)
      simp [hz]
  · intro h
    exact (h (Finset.mem_univ i)).elim

theorem diagonalApply_vanishes {s : ℕ} (A : Matrix (Fin s) (Fin s) K)
    (hA : ∀ i j,i<j → A i j=0) (a : K) (hd : ∀ i,A i i=a)
    (e x : TreeCombination K) {n : ℕ} (hx : vanishesBefore (algebraLift (mat A) x) n) :
    vanishesBefore (algebraLift (mat A) (diagonalApply e a x)) (n+1) := by
  rw [algebraLift_diagonalApply]
  intro i hi
  change algebraLift (mat A) e i *
    (A*ᵥalgebraLift (mat A) x-a • algebraLift (mat A) x) i=0
  rw [shifted_vanishes A hA a hd _ hx i hi,mul_zero]

theorem split_diagonalApply {κ : Type*} [Fintype κ]
    (D : Matrix κ κ K) (i : κ) (e x : TreeCombination K)
    (he : algebraLift (mat D) e=Pi.single i 1) (a c : K)
    (hx : algebraLift (mat D) x=Pi.single i c) :
    algebraLift (mat D) (diagonalApply e a x)=Pi.single i ((D i i-a)*c) := by
  rw [algebraLift_diagonalApply,he,hx,mat_apply,Matrix.mulVec_single]
  funext k
  by_cases hk : k=i
  · subst k
    simp
    ring
  · simp [Pi.single_eq_of_ne hk]

theorem split_diagonal_iterate {κ : Type*} [Fintype κ]
    (D : Matrix κ κ K) (i : κ) (e : TreeCombination K)
    (he : algebraLift (mat D) e=Pi.single i 1) (a : K) (ha : D i i≠a) (n : ℕ) :
    ∃ c : K,c≠0 ∧
      algebraLift (mat D) (iterate (fun _=>diagonalApply e a) e n)=Pi.single i c := by
  induction n with
  | zero => exact ⟨1,one_ne_zero,he⟩
  | succ n ih =>
    obtain ⟨c,hc,hec⟩:=ih
    refine ⟨(D i i-a)*c,mul_ne_zero (sub_ne_zero.mpr ha) hc,?_⟩
    rw [iterate]
    exact split_diagonalApply D i e _ he a c hec

/-- A single diagonal mismatch forces linear width growth for explicit
or prescribed-diagonal SDIRK prefixes. The constants do not depend
on the candidate common diagonal. -/
theorem split_diagonal_stage_bound {κ : Type*} [Fintype κ] {s : ℕ}
    (D : Matrix κ κ K) (out : κ→K) (A : Matrix (Fin s) (Fin s) K) (b : Fin s→K)
    (p G H : ℕ) (hA : ∀ i j,i<j → A i j=0) (a : K) (hd : ∀ i,A i i=a)
    (hprefix : ∀ t,t.order.val≤p → out ⬝ᵥΦ t D=b ⬝ᵥΦ t A)
    (hobs : ∀ v:κ→K,v≠0 → ∃ C : Stump,stumpCost C≤H ∧ algebraRead (mat D) (row out) C v≠0)
    (i : κ) (e : TreeCombination K) (he : algebraLift (mat D) e=Pi.single i 1)
    (hgrade : e∈low K G) (ha : D i i≠a) :
    p<G+s*(G+1)+H+1 := by
  let F := fun _ : ℕ=>diagonalApply e a
  have hnon : algebraLift (mat D) (iterate F e s)≠0 := by
    obtain ⟨c,hc,hx⟩:=split_diagonal_iterate D i e he a ha s
    change algebraLift (mat D) (iterate F e s)=Pi.single i c at hx
    rw [hx]
    intro hz
    apply hc
    simpa using congrFun hz i
  apply chronological_obstruction (mat D) (row out) A b p G (G+1) H F e ?_ hobs
    hgrade (fun _ _ _ hx=>diagonalApply_mem hgrade hx a)
    (fun _ x hx=>diagonalApply_vanishes A hA a hd e x hx) hnon
  intro t ht
  rw [algebraWeight_matrix,row_apply]
  exact hprefix t ht



/-- Any finite family of low-grade combinations that is independent
in an observable reference algebra is independent in a sufficiently
long matching prefix, irrespective of the candidate tableau class. -/
theorem bounded_independent_transfer {B P : Type*} [CommRing B] [Algebra K B]
    [CommRing P] [Algebra K P] {ι : Type*} [Fintype ι]
    (D : B→ₗ[K] B) (out : B→ₗ[K] K) (E : P→ₗ[K] P) (q : P→ₗ[K] K)
    (p G H : ℕ) (x : ι→TreeCombination K) (hx : ∀ i,x i∈low K G)
    (hprefix : ∀ t,t.order.val≤p → out (algebraWeight D t)=q (algebraWeight E t))
    (hobs : ∀ v:B,v≠0 → ∃ C : Stump,stumpCost C≤H ∧ algebraRead D out C v≠0)
    (hp : G+H+1≤p) (hli : LinearIndependent K (fun i=>algebraLift D (x i))) :
    LinearIndependent K (fun i=>algebraLift E (x i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let z := ∑ i,c i • x i
  have hz : z∈low K G :=
    Submodule.sum_mem _ (fun i _=>Submodule.smul_mem _ _ (hx i))
  have hE : algebraLift E z=0 := by
    simpa [z,map_sum,map_smul] using hc
  have hD : algebraLift D z=0 := by
    by_contra hn
    obtain ⟨C,hC,hread⟩:=hobs _ hn
    exact hread (annihilator_of_prefix D out E q p hprefix C hz (by omega) hE)
  have hlin := Fintype.linearIndependent_iff.mp hli c
  exact hlin (by simpa [z,map_sum,map_smul] using hD)

theorem split_coordinate_floor {κ : Type*} [Fintype κ] {s : ℕ}
    (D : Matrix κ κ K) (out : κ→K) (A : Matrix (Fin s) (Fin s) K) (b : Fin s→K)
    (p G H : ℕ) (e : κ→TreeCombination K)
    (he : ∀ i,algebraLift (mat D) (e i)=Pi.single i 1) (hgrade : ∀ i,e i∈low K G)
    (hprefix : ∀ t,t.order.val≤p → out ⬝ᵥΦ t D=b ⬝ᵥΦ t A)
    (hobs : ∀ v:κ→K,v≠0 → ∃ C : Stump,stumpCost C≤H ∧ algebraRead (mat D) (row out) C v≠0)
    (hp : G+H+1≤p) : Fintype.card κ≤s := by
  have hli : LinearIndependent K (fun i=>algebraLift (mat D) (e i)) := by
    simp only [he]
    exact Pi.linearIndependent_single_one κ K
  have h : ∀ t,t.order.val≤p → row out (algebraWeight (mat D) t)=row b (algebraWeight (mat A) t) := by
    intro t ht
    rw [algebraWeight_matrix,algebraWeight_matrix,row_apply,row_apply]
    exact hprefix t ht
  have hi := bounded_independent_transfer (mat D) (row out) (mat A) (row b) p G H
    e hgrade h hobs hp hli
  simpa using hi.fintype_card_le_finrank

/-- A finite reachable coordinate family has a common bounded grade
of representation, without any bound on the coefficient magnitudes. -/
theorem exists_bounded_coordinates {κ : Type*} [Fintype κ]
    (D : Matrix κ κ K)
    (hreach : ∀ i : κ, (Pi.single i 1 : κ→K)∈
      Submodule.span K (Set.range (algebraWeight (mat D)))) :
    ∃ G : ℕ, ∃ e : κ→TreeCombination K,
      (∀ i,algebraLift (mat D) (e i)=Pi.single i 1) ∧ (∀ i,e i∈low K G) := by
  choose g e hmem he using fun i=>exists_filtered_representation (mat D) (hreach i)
  let G:=Finset.univ.sup g
  refine ⟨G,e,he,fun i=>?_⟩
  exact low_mono K (Finset.le_sup (f:=g) (Finset.mem_univ i)) (hmem i)

/-- A single pair of grade and observation bounds applies to all
matching candidates, to the rank floor, the off-diagonal walk bound,
and every prescribed-diagonal mismatch bound. -/
theorem exists_uniform_split_bounds {κ : Type*} [Fintype κ]
    (D : Matrix κ κ K) (out : κ→K)
    (hreach : ∀ i : κ, (Pi.single i 1 : κ→K)∈
      Submodule.span K (Set.range (algebraWeight (mat D))))
    (hobs : ∀ v:κ→K,v≠0 → ∃ C : Stump,algebraRead (mat D) (row out) C v≠0) :
    ∃ G H : ℕ, ∀ (s p : ℕ) (A : Matrix (Fin s) (Fin s) K) (b : Fin s→K),
      (∀ t,t.order.val≤p → out ⬝ᵥΦ t D=b ⬝ᵥΦ t A) →
      (G+H+1≤p → Fintype.card κ≤s) ∧
      ((∀ i j,i<j → A i j=0) →
        (∃ v : ℕ→κ,∀ n,v (n+1)≠v n ∧ D (v (n+1)) (v n)≠0) →
        p<G+s*(2*G+1)+H+1) ∧
      ((∀ i j,i<j → A i j=0) → ∀ a : K,(∀ i,A i i=a) →
        (∃ i,D i i≠a) → p<G+s*(G+1)+H+1) := by
  obtain ⟨G,e,he,hgrade⟩:=exists_bounded_coordinates D hreach
  obtain ⟨H,hH⟩:=exists_observation_bound (mat D) (row out) hobs
  refine ⟨G,H,fun s p A b hp=>⟨?_,?_,?_⟩⟩
  · exact split_coordinate_floor D out A b p G H e he hgrade hp hH
  · rintro hA ⟨v,hv⟩
    exact split_walk_stage_bound D out A b p G H hA hp hH e he hgrade v hv
  · rintro hA a hd ⟨i,hi⟩
    exact split_diagonal_stage_bound D out A b p G H hA a hd hp hH i (e i) (he i) (hgrade i) hi


end
end RKResearch.Certified.FilteredChronological
