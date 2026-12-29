module
public import RKCert.ReviewedNative.MultiproductSampler
public import RKCert.ReviewedNative.SplitExtension

@[expose] public section
namespace RKResearch.Certified.NilpotentFeedback
open RKResearch FiniteRootedTree FilteredShift AlgebraSampling SplitExtension MultiproductSampler
open scoped Matrix FiniteRootedTree BigOperators Classical
noncomputable section
variable {K B S : Type*} [Field K] [CommRing B] [Algebra K B]
  [CommRing S] [Algebra K S] {s q H p : ℕ}

def feedbackOp (D : B→ₗ[K] B) (G : B→ₗ[K] S) (T : S→ₗ[K] S) :
    (B×S)→ₗ[K] (B×S) :=
  (D.comp (LinearMap.fst K B S)).prod (G.coprod T)

def branches : FiniteRootedTree→List FiniteRootedTree
  | .leaf=>[]
  | .butcherProduct t u=>u::branches t

theorem branch_order {t u : FiniteRootedTree} (hu : u∈branches t) :
    u.order.val<t.order.val := by
  induction t with
  | leaf => simp [branches] at hu
  | butcherProduct t v ht hv =>
    simp only [branches,List.mem_cons] at hu
    have ht0:=t.order.pos
    have hv0:=v.order.pos
    simp only [order,PNat.add_coe]
    rcases hu with rfl|hu
    · omega
    · have hh:=ht hu
      omega

theorem branches_length (t : FiniteRootedTree) : (branches t).length≤t.order.val-1 := by
  induction t with
  | leaf => decide
  | butcherProduct t u ht hu =>
    have ht0:=t.order.pos
    have hu0:=u.order.pos
    simp only [branches,List.length_cons,order,PNat.add_coe]
    omega

theorem feedback_first (D : B→ₗ[K] B) (G : B→ₗ[K] S) (T : S→ₗ[K] S) (t : FiniteRootedTree) :
    (algebraWeight (feedbackOp D G T) t).1=algebraWeight D t := by
  induction t with
  | leaf => rfl
  | butcherProduct t u ht hu =>
    change (algebraWeight (feedbackOp D G T) t).1*D (algebraWeight (feedbackOp D G T) u).1=_
    rw [ht,hu]
    rfl

theorem feedback_product (D : B→ₗ[K] B) (G : B→ₗ[K] S) (T : S→ₗ[K] S) (t : FiniteRootedTree) :
    (algebraWeight (feedbackOp D G T) t).2=
      ((branches t).map fun u=>G (algebraWeight D u)+T (algebraWeight (feedbackOp D G T) u).2).prod := by
  induction t with
  | leaf => rfl
  | butcherProduct t u ht hu =>
    change (algebraWeight (feedbackOp D G T) t).2 *
      (G (algebraWeight (feedbackOp D G T) u).1+T (algebraWeight (feedbackOp D G T) u).2)=_
    rw [ht,feedback_first]
    simp [branches,mul_comm]

def layerWeight (A : Matrix (Fin s) (Fin s) K) (U : Matrix (Fin q) (Fin s) K)
    (C : Matrix (Fin q) (Fin q) K) (i : Fin (H+1)) (t : FiniteRootedTree) : Fin q→K :=
  fun k=>Φ t (splitMatrix A U C (H+1)) (.inr (i,k))

/-- Every noninitial layer reads the exact upstream branch weight and
the previous downstream approximate branch weight. -/
theorem layer_product (D : B→ₗ[K] B) (G : B→ₗ[K] S) (T : S→ₗ[K] S)
    (X : S→ₗ[K] (Fin q→K)) (E : (Fin q→K)→ₗ[K] S)
    (A : Matrix (Fin s) (Fin s) K) (U : Matrix (Fin q) (Fin s) K)
    (hU : ∀ t : FiniteRootedTree,t.order.val≤p→ U*ᵥΦ t A=X (G (algebraWeight D t)))
    (i j : Fin (H+1)) (hij : i.val=j.val+1) (t : FiniteRootedTree) (ht : t.order.val≤p) :
    layerWeight A U (sampleMatrix (X.comp T) E) i t =
      ((branches t).map fun u=>X (G (algebraWeight D u)+T (E
        (layerWeight A U (sampleMatrix (X.comp T) E) j u)))).prod := by
  induction t with
  | leaf => rfl
  | butcherProduct t u ht' hu' =>
    have ht0:=t.order.pos
    have hu0:=u.order.pos
    simp only [order,PNat.add_coe] at ht
    funext k
    let C := sampleMatrix (X.comp T) E
    change Φ t (splitMatrix A U C (H+1)) (.inr (i,k))*
      (splitMatrix A U C (H+1)*ᵥΦ u (splitMatrix A U C (H+1))) (.inr (i,k))=_
    rw [new_action A U C _ i j hij]
    rw [show (fun l=>Φ u (splitMatrix A U C (H+1)) (.inl l))=Φ u A from funext (old_weight A U C u _)]
    rw [hU u (by omega)]
    change layerWeight A U C i t k *
      ((X (G (algebraWeight D u))) k+
        (C*ᵥlayerWeight A U C j u) k)=_
    rw [sampleMatrix_action,ht' (by omega)]
    simp [branches,map_add,mul_comm,C]

theorem prod_sub_mem {α : Type*} (I : Ideal S) (l : List α) (f g : α→S)
    (h : ∀ a∈l,f a-g a∈I) :
    (l.map f).prod-(l.map g).prod∈I := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha:=h a List.mem_cons_self
    have hl:=ih (fun b hb=>h b (List.mem_cons_of_mem _ hb))
    simp only [List.map_cons,List.prod_cons]
    rw [show f a*(l.map f).prod-g a*(l.map g).prod =
        (f a-g a)*(l.map f).prod+g a*((l.map f).prod-(l.map g).prod) by ring]
    exact I.add_mem (I.mul_mem_right _ ha) (I.mul_mem_left _ hl)

/-- A nilpotent ideal filtration bounds the number of Picard layers
even when the upstream inputs have arbitrarily large tree height. -/
theorem layer_error (D : B→ₗ[K] B) (G : B→ₗ[K] S) (T : S→ₗ[K] S)
    (X : S→ₗ[K] (Fin q→K)) (E : (Fin q→K)→ₗ[K] S) (hS : IsSampler (p-1) X E)
    (A : Matrix (Fin s) (Fin s) K) (U : Matrix (Fin q) (Fin s) K)
    (hU : ∀ t : FiniteRootedTree,t.order.val≤p→ U*ᵥΦ t A=X (G (algebraWeight D t)))
    (J : ℕ→Ideal S) (hJ0 : J 0=⊤)
    (hT : ∀ n v,v∈J n→ T v∈J (n+1)) :
    ∀ (i : Fin (H+1)) t,t.order.val≤p→
      E (layerWeight A U (sampleMatrix (X.comp T) E) i t)-
      (algebraWeight (feedbackOp D G T) t).2∈J i.val := by
  have hh (n : ℕ) (hn : n≤ H) : ∀ t : FiniteRootedTree,t.order.val≤p→
      E (layerWeight A U (sampleMatrix (X.comp T) E) (⟨n,by omega⟩ : Fin (H+1)) t)-
      (algebraWeight (feedbackOp D G T) t).2∈J n := by
    induction n with
    | zero =>
      intro t ht
      rw [hJ0]
      exact Submodule.mem_top
    | succ n ih =>
      intro t ht
      let i : Fin (H+1):=⟨n+1,by omega⟩
      let j : Fin (H+1):=⟨n,by omega⟩
      let f (u : FiniteRootedTree) := G (algebraWeight D u)+T (E
        (layerWeight A U (sampleMatrix (X.comp T) E) j u))
      let g (u : FiniteRootedTree) := G (algebraWeight D u)+T (algebraWeight (feedbackOp D G T) u).2
      change E (layerWeight A U (sampleMatrix (X.comp T) E) i t)-
        (algebraWeight (feedbackOp D G T) t).2∈J (n+1)
      rw [layer_product D G T X E A U hU i j rfl t ht,feedback_product]
      change E ((branches t).map (fun u=>X (f u))).prod-((branches t).map g).prod∈J (n+1)
      rw [←show ((branches t).map f).map X=(branches t).map (fun u=>X (f u)) by rw [List.map_map];rfl]
      rw [hS _ (by simp only [List.length_map]; exact (branches_length t).trans (Nat.sub_le_sub_right ht 1))]
      apply prod_sub_mem
      intro u hu
      have hu' : u.order.val≤p := (Nat.le_of_lt (branch_order hu)).trans ht
      have hv := ih (by omega) u hu'
      have hTv := hT n _ hv
      change (G (algebraWeight D u)+T (E (layerWeight A U (sampleMatrix (X.comp T) E) j u)))-
          (G (algebraWeight D u)+T (algebraWeight (feedbackOp D G T) u).2)∈J (n+1)
      rw [add_sub_add_left_eq_sub,←map_sub]
      exact hTv
  intro i t ht
  exact hh i.val (Nat.le_of_lt_succ i.isLt) t ht


/-- Nilpotent downstream feedback costs only (H+1) times the width
of one multiproduct sampler, not p copies of the upstream prefix. -/
theorem exists_feedback_extension (r : ℕ → ℕ → Prop)
    (hr : ∀ a b, r a b → a ≤ b) (D : B→ₗ[K] B) (G : B→ₗ[K] S) (T : S→ₗ[K] S)
    (X : S→ₗ[K] (Fin q→K)) (E : (Fin q→K)→ₗ[K] S) (hS : IsSampler (p-1) X E)
    (A : Matrix (Fin s) (Fin s) K) (hA : ∀ i j,r i.val j.val → A i j=0)
    (hOut : ∀ out : B→ₗ[K] K,∃ b,∀ t : FiniteRootedTree,t.order.val≤p→
      b ⬝ᵥΦ t A=out (algebraWeight D t))
    (J : ℕ→Ideal S) (hJ0 : J 0=⊤) (hJH : J H=⊥)
    (hT : ∀ n v,v∈J n→ T v∈J (n+1)) :
    ∃ A' : Matrix (Fin (s+(H+1)*q)) (Fin (s+(H+1)*q)) K,
      (∀ i j,r i.val j.val → A' i j=0) ∧
      ∀ out : (B×S)→ₗ[K] K,∃ b,∀ t : FiniteRootedTree,t.order.val≤p→
        b ⬝ᵥΦ t A'=out (algebraWeight (feedbackOp D G T) t) := by
  choose U hU using fun k : Fin q=>hOut ((LinearMap.proj k).comp (X.comp G))
  let V : Matrix (Fin q) (Fin s) K := Matrix.of U
  have hU' : ∀ t : FiniteRootedTree,t.order.val≤p→
      V*ᵥΦ t A=X (G (algebraWeight D t)) :=
    fun t ht=>funext (fun k=>hU k t ht)
  let C := sampleMatrix (X.comp T) E
  let i : Fin (H+1) := ⟨H,by omega⟩
  have hlast (t : FiniteRootedTree) (ht : t.order.val≤p) :
      E (layerWeight A V C i t)=(algebraWeight (feedbackOp D G T) t).2 := by
    have hh:=layer_error (H:=H) D G T X E hS A V hU' J hJ0 hT i t ht
    change E (layerWeight A V C i t)-(algebraWeight (feedbackOp D G T) t).2∈J H at hh
    rw [hJH] at hh
    exact sub_eq_zero.mp (Ideal.mem_bot.mp hh)
  let e := (layout s (H+1) q).symm
  refine ⟨(splitMatrix A V C (H+1)).submatrix e e,?_,fun out=>?_⟩
  · intro i j hij
    apply split_lower_rel r hr A V C hA
    simpa [e] using hij
  · let o₀ := out.comp (LinearMap.inl K B S)
    let o₁ := out.comp (LinearMap.inr K B S)
    obtain ⟨b,hb⟩:=hOut o₀
    let f := sampleOutput o₁ E
    refine ⟨splitOutput b f (H+1) ∘ e,fun t ht=>?_⟩
    rw [←TreeOrderEquiv.stage e (splitMatrix A V C (H+1)) t]
    rw [show (splitOutput b f (H+1) ∘ e) ⬝ᵥ (Φ t (splitMatrix A V C (H+1)) ∘ e)=
      splitOutput b f (H+1) ⬝ᵥΦ t (splitMatrix A V C (H+1)) from
      Equiv.sum_comp e (fun j=>splitOutput b f (H+1) j*Φ t (splitMatrix A V C (H+1)) j)]
    have hsum : splitOutput b f (H+1) ⬝ᵥΦ t (splitMatrix A V C (H+1))=
        b ⬝ᵥΦ t A+f ⬝ᵥlayerWeight A V C i t := by
      simp only [dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,splitOutput]
      congr 1
      · apply Finset.sum_congr rfl
        intro k _
        exact congrArg (fun w=>b k*w) (old_weight A V C t (H+1) k)
      · rw [Finset.sum_eq_single i]
        · simp [i,layerWeight]
        · intro j _ hj
          apply Finset.sum_eq_zero
          intro k _
          have hn : j.val≠H := fun h=>hj (Fin.ext h)
          simp [hn]
        · intro hn
          exact (hn (Finset.mem_univ _)).elim
    rw [hsum,hb t ht,show f ⬝ᵥlayerWeight A V C i t=o₁ (E (layerWeight A V C i t)) from
        sampleOutput_action o₁ E _,hlast t ht]
    let w := algebraWeight (feedbackOp D G T) t
    rw [←feedback_first D G T]
    change out (w.1,0)+out (0,w.2)=out w
    rw [←map_add]
    congr 1
    exact Prod.ext (by simp) (by simp)

theorem exists_erk_feedback_extension (D : B→ₗ[K] B) (G : B→ₗ[K] S) (T : S→ₗ[K] S)
    (X : S→ₗ[K] (Fin q→K)) (E : (Fin q→K)→ₗ[K] S) (hS : IsSampler (p-1) X E)
    (A : Matrix (Fin s) (Fin s) K) (hA : ∀ i j,i≤ j→ A i j=0)
    (hOut : ∀ out : B→ₗ[K] K,∃ b,∀ t : FiniteRootedTree,t.order.val≤p→
      b ⬝ᵥΦ t A=out (algebraWeight D t))
    (J : ℕ→Ideal S) (hJ0 : J 0=⊤) (hJH : J H=⊥)
    (hT : ∀ n v,v∈J n→ T v∈J (n+1)) :
    ∃ A' : Matrix (Fin (s+(H+1)*q)) (Fin (s+(H+1)*q)) K,
      (∀ i j,i≤ j→ A' i j=0) ∧
      ∀ out : (B×S)→ₗ[K] K,∃ b,∀ t : FiniteRootedTree,t.order.val≤p→
        b ⬝ᵥΦ t A'=out (algebraWeight (feedbackOp D G T) t) :=
  exists_feedback_extension (· ≤ ·) (fun _ _ h => h) D G T X E hS A hA hOut J hJ0 hJH hT

section Perfect
variable [Infinite K] [PerfectField K] [FiniteDimensional K S] [Nontrivial S]

/-- Uniform linear overhead for every bounded-nilpotence downstream
operator, even when driven by an upstream algebra of unbounded height. -/
theorem exists_feedback_linear_overhead (r : ℕ → ℕ → Prop)
    (hr : ∀ a b, r a b → a ≤ b) (H : ℕ) :
    ∃ c : ℕ,0<c ∧ ∀ (D : B→ₗ[K] B) (G : B→ₗ[K] S) (T : S→ₗ[K] S)
      (p : ℕ) (hp : 0 < p) (s : ℕ) (A : Matrix (Fin s) (Fin s) K),
      (∀ i j,r i.val j.val → A i j=0) →
      (∀ out : B→ₗ[K] K,∃ b,∀ t : FiniteRootedTree,t.order.val≤p→
        b ⬝ᵥΦ t A=out (algebraWeight D t)) →
      (∃ J : ℕ→Ideal S,J 0=⊤ ∧ J H=⊥ ∧ ∀ n v,v∈J n→ T v∈J (n+1)) →
      ∃ A' : Matrix (Fin (s+c*p)) (Fin (s+c*p)) K,
        (∀ i j,r i.val j.val → A' i j=0) ∧
        ∀ out : (B×S)→ₗ[K] K,∃ b,∀ t : FiniteRootedTree,t.order.val≤p→
          b ⬝ᵥΦ t A'=out (algebraWeight (feedbackOp D G T) t) := by
  obtain ⟨c,hc,hs⟩:=exists_linear_sampler (K:=K) (B:=S)
  refine ⟨(H+1)*c,Nat.mul_pos (Nat.succ_pos _) hc,fun D G T p hp s A hA hout hJ=>?_⟩
  obtain ⟨J,hJ0,hJH,hT⟩:=hJ
  obtain ⟨X,E,hS⟩:=hs (p-1)
  have hsize : p-1+1=p := by omega
  have hcard : s+((H+1)*c)*p=s+(H+1)*(c*(p-1+1)) := by rw [hsize,Nat.mul_assoc]
  rw [hcard]
  exact exists_feedback_extension r hr D G T X E hS A hA hout J hJ0 hJH hT


theorem exists_erk_feedback_linear_overhead (H : ℕ) :
    ∃ c : ℕ,0<c ∧ ∀ (D : B→ₗ[K] B) (G : B→ₗ[K] S) (T : S→ₗ[K] S)
      (p : ℕ) (hp : 0 < p) (s : ℕ) (A : Matrix (Fin s) (Fin s) K),
      (∀ i j,i≤ j→ A i j=0) →
      (∀ out : B→ₗ[K] K,∃ b,∀ t : FiniteRootedTree,t.order.val≤p→
        b ⬝ᵥΦ t A=out (algebraWeight D t)) →
      (∃ J : ℕ→Ideal S,J 0=⊤ ∧ J H=⊥ ∧ ∀ n v,v∈J n→ T v∈J (n+1)) →
      ∃ A' : Matrix (Fin (s+c*p)) (Fin (s+c*p)) K,
        (∀ i j,i≤ j→ A' i j=0) ∧
        ∀ out : (B×S)→ₗ[K] K,∃ b,∀ t : FiniteRootedTree,t.order.val≤p→
          b ⬝ᵥΦ t A'=out (algebraWeight (feedbackOp D G T) t) :=
  exists_feedback_linear_overhead (· ≤ ·) (fun _ _ h => h) H

theorem feedbackOp_sub_scalar (D : B→ₗ[K] B) (G : B→ₗ[K] S)
    (T : S→ₗ[K] S) (a : K) :
    feedbackOp D G T-a • LinearMap.id =
      feedbackOp (D-a • LinearMap.id) G (T-a • LinearMap.id) := by
  apply LinearMap.ext
  intro v
  apply Prod.ext
  · rfl
  · change G v.1+T v.2-a • v.2=G v.1+(T v.2-a • v.2)
    rw [add_sub_assoc]

/-- Common-diagonal extension is obtained by performing the explicit
extension for the shifted upstream and shifted downstream maps. -/
theorem exists_sdirk_feedback_linear_overhead (H : ℕ) :
    ∃ c : ℕ,0<c ∧ ∀ (D : B→ₗ[K] B) (G : B→ₗ[K] S) (T : S→ₗ[K] S) (a : K)
      (p : ℕ) (hp : 0 < p) (s : ℕ) (A : Matrix (Fin s) (Fin s) K),
      (∀ i j,i≤ j→ A i j=0) →
      (∀ out : B→ₗ[K] K,∃ b,∀ t : FiniteRootedTree,t.order.val≤p→
        b ⬝ᵥΦ t A=out (algebraWeight (D-a • LinearMap.id) t)) →
      (∃ J : ℕ→Ideal S,J 0=⊤ ∧ J H=⊥ ∧
        ∀ n v,v∈J n→ (T-a • LinearMap.id : S→ₗ[K] S) v∈J (n+1)) →
      ∃ A' : Matrix (Fin (s+c*p)) (Fin (s+c*p)) K,
        (∀ i j,i<j→ A' i j=0) ∧ (∀ i,A' i i=a) ∧
        ∀ out : (B×S)→ₗ[K] K,∃ b,∀ t : FiniteRootedTree,t.order.val≤p→
          b ⬝ᵥΦ t A'=out (algebraWeight (feedbackOp D G T) t) := by
  obtain ⟨c,hc,h⟩:=exists_erk_feedback_linear_overhead (K:=K) (B:=B) (S:=S) H
  refine ⟨c,hc,fun D G T a p hp s A hA hout hJ=>?_⟩
  obtain ⟨A',hA',hOut⟩:=h (D-a • LinearMap.id) G (T-a • LinearMap.id) p hp s A hA hout hJ
  refine ⟨A'+a • 1,?_,?_,fun out=>?_⟩
  · intro i j hij
    simp [hA' i j hij.le,Matrix.one_apply_ne hij.ne]
  · intro i
    simp [hA' i i le_rfl]
  · obtain ⟨b,hb⟩:=hOut out
    have hh : ∀ t,t.order.val≤p→ b ⬝ᵥΦ t A'=out (algebraWeight (feedbackOp D G T-a • LinearMap.id) t) := by
      rw [feedbackOp_sub_scalar]
      exact hb
    exact ⟨b,fun t ht=>by
      simpa [sub_add_cancel] using algebra_tableau_prefix_shift (feedbackOp D G T-a • LinearMap.id) out A' b p a hh t ht⟩

end Perfect

end
end RKResearch.Certified.NilpotentFeedback
