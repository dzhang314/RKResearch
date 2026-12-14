module
public import RKCert.NodalPrimitive

@[expose] public section

/-! # Prefix-detected Hermite gain for causal operators
The obstruction is simultaneous on all selected nodes. No spatial ordering
on nodes, no nonnegative weights, and no preselected independent rows occur. -/
namespace RKCert.Endpoint
open Polynomial
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] {s : ℕ}

def blockMask (c : Fin s → K) (a : K) (v : Fin s → K) : Fin s → K :=
  fun i => if c i=a then v i else 0

def MaskInvariant (c : Fin s → K) (U : Submodule K (Fin s → K)) : Prop :=
  ∀ a v, v∈U → blockMask c a v ∈ U

/-- Rows in the same node block can be matched with an independent member of U. -/
def blockMatch (c v : Fin s → K) (U : Submodule K (Fin s → K))
    (a : K) (n : ℕ) : Prop :=
  ∃ w∈U, ∀ i : Fin s, i.val<n → c i=a → w i=v i

def failedNodes (c v : Fin s → K) (U : Submodule K (Fin s → K)) (n : ℕ) : Finset K :=
  (Finset.univ.image c).filter (fun a => a≠0 ∧ ¬blockMatch c v U a n)

theorem mem_failedNodes {c v : Fin s → K} {U : Submodule K (Fin s → K)} {a : K} {n : ℕ} :
    a ∈ failedNodes c v U n ↔ a≠0 ∧ ¬blockMatch c v U a n := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨?_,h⟩⟩
  by_contra hn
  apply h.2
  refine ⟨0,U.zero_mem,fun i _ hi => ?_⟩
  exact False.elim (hn (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩))

@[simp] theorem failedNodes_zero (c v : Fin s → K) (U : Submodule K (Fin s → K)) :
    failedNodes c v U 0=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a h
  apply (mem_failedNodes.mp h).2
  exact ⟨0,U.zero_mem,fun i hi => False.elim (Nat.not_lt_zero _ hi)⟩

theorem failedNodes_mono (c v : Fin s → K) (U : Submodule K (Fin s → K)) {m n : ℕ}
    (h : m≤n) : failedNodes c v U m ⊆ failedNodes c v U n := by
  intro a ha
  obtain ⟨hn,hm⟩ := mem_failedNodes.mp ha
  refine mem_failedNodes.mpr ⟨hn,fun ⟨w,hw,hwn⟩ => hm ⟨w,hw,?_⟩⟩
  exact fun i hi => hwn i (hi.trans_le h)

/-- Revealing one chronological coordinate can spoil at most its own local block. -/
theorem failedNodes_step (c v : Fin s → K) (U : Submodule K (Fin s → K)) (k : Fin s) :
    failedNodes c v U (k.val+1) ⊆ insert (c k) (failedNodes c v U k.val) := by
  intro a ha
  obtain ⟨hn,hbad⟩ := mem_failedNodes.mp ha
  by_cases eq : c k=a
  · exact Finset.mem_insert.mpr (Or.inl eq.symm)
  apply Finset.mem_insert_of_mem
  refine mem_failedNodes.mpr ⟨hn,fun ⟨w,hw,hmatch⟩ => hbad ⟨w,hw,?_⟩⟩
  intro i hi hci
  apply hmatch i _ hci
  by_contra! hh
  have e : i.val=k.val := by omega
  exact eq ((Fin.ext e) ▸ hci)

/-- At the r-th detected nonzero node, the old failures have size r−1,
and the new node is the one at the revealing row. -/
theorem exists_rth_failure (c v : Fin s → K) (U : Submodule K (Fin s → K))
    {r : ℕ} (hr : 0<r) (hc : r≤(failedNodes c v U s).card) :
    ∃ k : Fin s, (failedNodes c v U k.val).card + 1 = r ∧
      c k ∉ failedNodes c v U k.val ∧ c k ∈ failedNodes c v U (k.val+1) := by
  classical
  let B := failedNodes c v U
  have hExist : ∃ n : ℕ, r≤(B n).card := ⟨s,hc⟩
  let n := Nat.find hExist
  have hn : r≤(B n).card := Nat.find_spec hExist
  have hnle : n≤s := Nat.find_min' hExist hc
  have hnpos : 0<n := by
    by_contra! hh
    have he : n=0 := by omega
    simp [he,B] at hn
    omega
  let k : Fin s := ⟨n-1,by omega⟩
  have hk : k.val+1=n := by dsimp [k]; omega
  have hlo : (B k.val).card<r := lt_of_not_ge (Nat.find_min hExist (by omega : k.val<n))
  have sub : B n ⊆ insert (c k) (B k.val) := hk ▸ failedNodes_step c v U k
  have hhi := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  have hnew : c k ∉ B k.val := by
    intro hh
    have hl := Finset.card_le_card (Finset.insert_eq_of_mem hh ▸ sub : B n ⊆ B k.val)
    omega
  have had : c k∈B n := by
    by_contra hh
    have hsub : B n ⊆ B k.val := by
      intro x hx
      rcases Finset.mem_insert.mp (sub hx) with he|hr
      · exact False.elim (hh (he ▸ hx))
      · exact hr
    have := Finset.card_le_card hsub
    omega
  exact ⟨k,(show (B k.val).card+1=r by omega),hnew,hk ▸ had⟩

/-- Independent choices at the nodes combine by their disjoint masks. -/
def assembleBlocks (c : Fin s → K) (g : K → Fin s → K) : Fin s → K :=
  ∑ a ∈ Finset.univ.image c, blockMask c a (g a)

@[simp] theorem assembleBlocks_apply (c : Fin s → K) (g : K → Fin s → K) (i : Fin s) :
    assembleBlocks c g i = g (c i) i := by
  rw [assembleBlocks,Finset.sum_apply,Finset.sum_eq_single (c i)]
  · simp [blockMask]
  · intro a _ ha; simp [blockMask,Ne.symm ha]
  · intro ha; exact False.elim (ha (Finset.mem_image_of_mem _ (Finset.mem_univ _)))

theorem assembleBlocks_mem (c : Fin s → K) {U : Submodule K (Fin s → K)}
    (hU : MaskInvariant c U) (g : K → Fin s → K) (hg : ∀a,g a∈U) : assembleBlocks c g∈U :=
  U.sum_mem fun a _ => hU a (g a) (hg a)

theorem mulByBlock_mem (c : Fin s → K) {U : Submodule K (Fin s → K)}
    (hU : MaskInvariant c U) (g : K → K) {v : Fin s → K} (hv : v∈U) :
    (fun i => g (c i)*v i) ∈ U := by
  let w (a : K) := g a • v
  have h := assembleBlocks_mem c hU w (fun a => U.smul_mem _ hv)
  have he : assembleBlocks c w = fun i => g (c i)*v i := by ext i; simp [w]
  rwa [he] at h

/-- There is ONE simultaneous prefix lift of Hv in U, not one unrelated
choice per output functional. H only has to kill all already failed blocks. -/
theorem exists_masked_prefix_lift (c v : Fin s → K) {U : Submodule K (Fin s → K)}
    (hU : MaskInvariant c U) (k : ℕ) (H : K[X]) (h0 : H.eval 0=0)
    (hbad : ∀ a ∈ failedNodes c v U k, H.eval a=0) :
    ∃ w∈U, ∀ i : Fin s, i.val<k → w i=H.eval (c i)*v i := by
  classical
  have localMatch (a : K) : ∃ w∈U, ∀ i : Fin s, i.val<k → c i=a → w i=H.eval a*v i := by
    by_cases h : blockMatch c v U a k
    · obtain ⟨w,hw,hm⟩ := h
      exact ⟨H.eval a • w,U.smul_mem _ hw,fun i hi he => by simp [hm i hi he]⟩
    · have hz : H.eval a=0 := by
        by_cases he : a=0
        · simpa [he] using h0
        · exact hbad a (mem_failedNodes.mpr ⟨he,h⟩)
      exact ⟨0,U.zero_mem,by simp [hz]⟩
  choose w hw hmatch using localMatch
  refine ⟨assembleBlocks c w,assembleBlocks_mem c hU w hw,fun i hi => ?_⟩
  rw [assembleBlocks_apply,hmatch (c i) i hi rfl]

/-- Polynomial values multiplied by a (possibly signed or zero) base column. -/
def weightedEval (c v : Fin s → K) : K[X] →ₗ[K] (Fin s → K) :=
  LinearMap.pi (fun i => v i • Polynomial.leval (c i))

@[simp] theorem weightedEval_apply (c v : Fin s → K) (P : K[X]) (i : Fin s) :
    weightedEval c v P i = P.eval (c i) * v i := by simp [weightedEval,mul_comm]

def StrictlyCausal (N : (Fin s → K) →ₗ[K] (Fin s → K)) : Prop :=
  ∀ (i : Fin s) (x y : Fin s → K), (∀ j < i, x j=y j) → N x i=N y i

def InclusiveCausal (N : (Fin s → K) →ₗ[K] (Fin s → K)) : Prop :=
  ∀ (i : Fin s) (x y : Fin s → K), (∀ j ≤ i, x j=y j) → N x i=N y i

theorem inclusive_nodal_primitive_zero [CharZero K] (S : Finset K)
    (Q : K[X]) (hd : Q.natDegree+1<S.card)
    (hv : ∀ a∈S, a≠0 → (formalPrimitive (nodalHull S*Q)).eval a=0) :
    Q=0 := by
  let F := formalPrimitive (nodalHull S * Q)
  have hroot (a : K) (ha : a∈S) : F.IsRoot a := by
    by_cases h : a=0
    · subst a; exact formalPrimitive_eval_zero _
    · exact hv a ha h
  have hdouble (a : K) (ha : a∈S) : F.derivative.IsRoot a := by
    dsimp only [F]
    rw [derivative_formalPrimitive]
    simp [IsRoot,nodalHull_eval_of_mem ha]
  by_contra hQ
  have hF : F≠0 := by
    intro hf
    have he := congrArg Polynomial.derivative hf
    simp [F,(monic_nodalHull S).ne_zero,hQ] at he
  have hsq (a : K) (ha : a∈S) : (X-C a)^2 ∣ F :=
    (le_rootMultiplicity_iff hF).mp ((one_lt_rootMultiplicity_iff_isRoot hF).mpr
      ⟨hroot a ha,hdouble a ha⟩)
  have hdiv : nodalHull S ^ 2 ∣ F := by
    rw [nodalHull,←Finset.prod_pow]
    exact Finset.prod_dvd_of_coprime (fun a _ b _ hn =>
      (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hn).isUnit).pow) hsq
  have h1 := natDegree_formalPrimitive_le (nodalHull S*Q)
  have h2 := natDegree_mul_le (p:=nodalHull S) (q:=Q)
  rw [natDegree_nodalHull] at h2
  have h3 : (nodalHull S ^ 2).natDegree=2*S.card := by
    rw [natDegree_pow,natDegree_nodalHull,Nat.mul_comm]
  apply hF (eq_zero_of_dvd_of_natDegree_lt hdiv _)
  rw [h3]
  dsimp [F] at *
  omega

variable [CharZero K]

omit [CharZero K] in
/-- Additive rank from a family of jointly independent lifts modulo U. -/
theorem finrank_add_of_independent_mod {U Z : Submodule K (Fin s → K)}
    (hu : U≤Z) {n : ℕ} (L : (Fin n → K) →ₗ[K] (Fin s → K))
    (hl : ∀ q,L q∈Z) (hk : ∀ q,L q∈U → q=0) :
    Module.finrank K U + n ≤ Module.finrank K Z := by
  let M := U.subtype.comp (LinearMap.fst K U (Fin n → K)) + L.comp (LinearMap.snd K U (Fin n → K))
  let J := M.codRestrict Z (fun v => Z.add_mem (hu v.1.property) (hl v.2))
  have hin : Function.Injective J := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨v,q⟩ he
    have hzero : v.val+L q=0 := congrArg Subtype.val he
    have heq : L q = -v.val := eq_neg_of_add_eq_zero_right hzero
    have hq := hk q (heq ▸ U.neg_mem v.property)
    subst q
    have hv : v=0 := Subtype.ext (by simpa using hzero)
    simp [hv]
  have hr := LinearMap.finrank_le_finrank_of_injective hin
  simpa only [Module.finrank_prod,Module.finrank_pi,Fintype.card_fin] using hr

omit [CharZero K] in
/-- The observations run through k. Their inputs need agree only on the
first n rows: take n=k for strict causality, n=k+1 for weak causality.
The polynomial H clears that input prefix; detection uses the output prefix. -/
theorem hermite_family_on_prefix (c v : Fin s → K) (U : Submodule K (Fin s → K))
    (N : (Fin s → K) →ₗ[K] (Fin s → K)) (hU : MaskInvariant c U)
    (J : K[X] →ₗ[K] K[X]) (r budget : ℕ) (hr : 0<r) (k : Fin s) (n : ℕ)
    (causal : ∀ i : Fin s, i.val<k.val+1 → ∀ x y : Fin s → K,
      (∀ j : Fin s, j.val<n → x j=y j) → N x i=N y i)
    (H : K[X]) (hd : H.natDegree+r ≤ budget) (h0 : H.eval 0=0)
    (hbad : ∀ a ∈ failedNodes c v U n, H.eval a=0)
    (detect : ∀ Q : K[X], Q.natDegree<r →
      (∀ a ∈ failedNodes c v U (k.val+1), (J (H * Q)).IsRoot a) → Q=0) :
    ∃ B D : (Fin r → K) →ₗ[K] (Fin s → K),
      (∀ q, B q ∈ U) ∧
      (∀ q, ∃ P : K[X], P.natDegree+1 ≤ budget ∧ D q =
        weightedEval c v (J P) - N (weightedEval c v P) + N (B q)) ∧
      (∀ q, D q∈U → q=0) := by
  obtain ⟨w,hw,hwP⟩ := exists_masked_prefix_lift c v hU n H h0 hbad
  let Bv := weightedEval c v
  let Bw := weightedEval c w
  let LH := LinearMap.mulLeft K H
  let G := (Bv.comp J - N.comp Bv).comp LH + N.comp Bw
  let L := G.comp (ofFn r)
  have eqL (q : Fin r → K) : L q =
      weightedEval c v (J (H * ofFn r q)) -
      N (weightedEval c v (H*ofFn r q)) + N (weightedEval c w (ofFn r q)) := rfl
  have hker (q : Fin r → K) (hqu : L q∈U) : q=0 := by
    let Q := ofFn r q
    let F := J (H*Q)
    have hprefix (i : Fin s) (hi : i.val < k.val+1) : L q i = F.eval (c i)*v i := by
      have he : N (weightedEval c v (H*Q)) i = N (weightedEval c w Q) i := by
        apply causal i hi
        intro j hj
        rw [weightedEval_apply,weightedEval_apply,hwP j hj,eval_mul]
        ac_rfl
      rw [eqL]
      simp only [Pi.add_apply,Pi.sub_apply]
      change _ - N (weightedEval c v (H*Q)) i + N (weightedEval c w Q) i = _
      rw [he,sub_add_cancel,weightedEval_apply]
    have vanish (a : K) (ha : a∈failedNodes c v U (k.val+1)) : F.IsRoot a := by
      change F.eval a=0
      by_contra h
      apply (mem_failedNodes.mp ha).2
      refine ⟨(F.eval a)⁻¹ • L q,U.smul_mem _ hqu,?_⟩
      intro i hi hci
      change (F.eval a)⁻¹*L q i=v i
      rw [hprefix i hi,hci,← mul_assoc,inv_mul_cancel₀ h,one_mul]
    apply injective_ofFn r
    rw [map_zero]
    exact detect Q (ofFn_natDegree_lt hr q) vanish
  let E := Bw.comp (ofFn r)
  refine ⟨E,L,?_,?_,hker⟩
  · intro q
    have e : E q = (fun i => (ofFn r q).eval (c i)*w i) := by
      ext i; exact weightedEval_apply ..
    rw [e]; exact mulByBlock_mem c hU (fun a => (ofFn r q).eval a) hw
  · intro q
    refine ⟨H*ofFn r q,?_,eqL q⟩
    have dQ := ofFn_natDegree_lt hr q
    have dHQ := natDegree_mul_le (p:=H) (q:=ofFn r q)
    omega

omit [CharZero K] in
/-- Build the causal Hermite family from the chosen linear primitive and
the corresponding scalar nodal observation test. The prefix and rank
argument does not need characteristic zero or any particular primitive. -/
theorem exists_causal_hermite_family_of_primitive (c v : Fin s → K) (U : Submodule K (Fin s → K))
    (N : (Fin s → K) →ₗ[K] (Fin s → K)) (hN : StrictlyCausal N) (hU : MaskInvariant c U)
    (J : K[X] →ₗ[K] K[X]) (r : ℕ)
    (detect : ∀ (S : Finset K) (z : K) (Q : K[X]), S.card=r → z ∉ S →
      Q.natDegree < S.card → (∀ a ∈ S, a ≠ 0 → (J (nodalHull S * Q)).IsRoot a) →
      (J (nodalHull S * Q)).IsRoot z → Q=0)
    (hrpos : 0<r) (hcount : r≤(failedNodes c v U s).card) :
    ∃ (m : ℕ), m=r ∧ ∃ (B D : (Fin m → K) →ₗ[K] (Fin s → K)),
      (∀ q, B q ∈ U) ∧
      (∀ q, ∃ P : K[X], P.natDegree+1 ≤ 2*r ∧ D q =
        weightedEval c v (J P) - N (weightedEval c v P) + N (B q)) ∧
      (∀ q, D q∈U → q=0) := by
  classical
  obtain ⟨k,hs,hnew,hkbad⟩ := exists_rth_failure c v U hrpos hcount
  let B := failedNodes c v U k.val
  let S := insert 0 B
  let z := c k
  have hz : z≠0 := (mem_failedNodes.mp hkbad).1
  have h0B : 0∉B := fun h => (mem_failedNodes.mp h).1 rfl
  have hScard : S.card=r := by simpa [S,B,Finset.card_insert_of_notMem h0B] using hs
  have hzS : z∉S := fun h => (Finset.mem_insert.mp h).elim hz hnew
  have h0S : 0∈S := Finset.mem_insert_self _ _
  let H := nodalHull S
  refine ⟨r,rfl,hermite_family_on_prefix c v U N hU J r (2*r) hrpos k k.val ?_ H ?_
    (nodalHull_eval_of_mem h0S) (fun a ha => nodalHull_eval_of_mem (Finset.mem_insert_of_mem ha)) ?_⟩
  · intro i hi x y eq
    exact hN i x y (fun j hj => eq j (Nat.lt_of_lt_of_le hj (Nat.le_of_lt_succ hi)))
  · rw [show H.natDegree=S.card from natDegree_nodalHull S,hScard,two_mul]
  · intro Q hQ vanish
    apply detect S z Q hScard hzS (hScard.symm ▸ hQ)
    · intro a ha han
      obtain hab := (Finset.mem_insert.mp ha).resolve_left han
      exact vanish a (failedNodes_mono c v U (Nat.le_succ _) hab)
    · exact vanish z hkbad

/-- Weak causality requires H to vanish at the newly detected node as
well. This adds exactly one degree to the same prefix construction. -/
theorem exists_inclusive_hermite_family (c v : Fin s → K) (U : Submodule K (Fin s → K))
    (N : (Fin s → K) →ₗ[K] (Fin s → K)) (hN : InclusiveCausal N)
    (hU : MaskInvariant c U) {r : ℕ} (hr : 0<r)
    (hcount : r≤(failedNodes c v U s).card) :
    ∃ B D : (Fin r → K) →ₗ[K] (Fin s → K),
      (∀ q, B q ∈ U) ∧
      (∀ q, ∃ P : K[X], P.natDegree+1 ≤ 2*r+1 ∧ D q =
        weightedEval c v (formalPrimitive P) - N (weightedEval c v P) + N (B q)) ∧
      (∀ q, D q∈U → q=0) := by
  classical
  obtain ⟨k,hs,hnew,hkbad⟩ := exists_rth_failure c v U hr hcount
  let B := failedNodes c v U (k.val+1)
  let S := insert 0 B
  have hB : B=insert (c k) (failedNodes c v U k.val) := by
    apply Finset.Subset.antisymm (failedNodes_step c v U k)
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl|hm
    · exact hkbad
    · exact failedNodes_mono c v U (Nat.le_succ _) hm
  have h0B : 0∉B := fun h => (mem_failedNodes.mp h).1 rfl
  have hScard : S.card=r+1 := by
    simp only [S,Finset.card_insert_of_notMem h0B]
    rw [hB,Finset.card_insert_of_notMem hnew,hs]
  have h0S : 0∈S := Finset.mem_insert_self _ _
  let H := nodalHull S
  apply hermite_family_on_prefix c v U N hU formalPrimitiveLinear r (2*r+1) hr k (k.val+1)
    (fun i hi x y eq => hN i x y (fun j hj => eq j (Nat.lt_of_le_of_lt hj hi))) H
    (by rw [show H.natDegree=S.card from natDegree_nodalHull S]; omega)
    (nodalHull_eval_of_mem h0S) (fun a ha => nodalHull_eval_of_mem (Finset.mem_insert_of_mem ha))
  intro Q hQ vanish
  exact inclusive_nodal_primitive_zero S Q (by omega)
    (fun a ha han => vanish a ((Finset.mem_insert.mp ha).resolve_left han))

/-- A common family of simultaneous prefix lifts: Bq is in the block-invariant
space U, Dq is N(Bq) minus one genuine primitive defect of degree at most
2r, and Dq in U forces q to vanish. The same family gives both directions
of the Hermite rank estimate, without choosing unrelated local rows. -/
theorem exists_causal_hermite_family (c v : Fin s → K) (U : Submodule K (Fin s → K))
    (N : (Fin s → K) →ₗ[K] (Fin s → K)) (hN : StrictlyCausal N) (hU : MaskInvariant c U)
    (r : ℕ) (hrpos : 0<r) (hcount : r≤(failedNodes c v U s).card) :
    ∃ (m : ℕ), m=r ∧ ∃ (B D : (Fin m → K) →ₗ[K] (Fin s → K)),
      (∀ q, B q ∈ U) ∧
      (∀ q, ∃ P : K[X], P.natDegree+1 ≤ 2*r ∧ D q =
        weightedEval c v (formalPrimitive P) - N (weightedEval c v P) + N (B q)) ∧
      (∀ q, D q∈U → q=0) := by
  exact exists_causal_hermite_family_of_primitive c v U N hN hU formalPrimitiveLinear r
    (fun S z Q _ hz hd => nodal_primitive_zero S hz Q hd) hrpos hcount

/-- General outgoing nodal Hermite gain. U need only be node-mask invariant.
Strictness is an actual prefix condition on N. Each primitive defect and N(U)
lies in Z, which also contains U. As soon as r distinct nonzero blocks detect
the base column, at least r new dimensions in Z/U are compulsory. -/
theorem outgoing_nodal_gain (c v : Fin s → K) (U Z : Submodule K (Fin s → K))
    (N : (Fin s → K) →ₗ[K] (Fin s → K)) (hN : StrictlyCausal N) (hU : MaskInvariant c U)
    (hUZ : U≤Z) (hNU : ∀ w∈U, N w∈Z) (r : ℕ)
    (hcount : r≤(failedNodes c v U s).card)
    (hprim : ∀ P : K[X], P.natDegree+1 ≤ 2*r →
      N (weightedEval c v P) - weightedEval c v (formalPrimitive P) ∈ Z) :
    Module.finrank K U + r ≤ Module.finrank K Z := by
  by_cases hr : r=0
  · simpa [hr] using Submodule.finrank_mono hUZ
  obtain ⟨m,rfl,B,D,hB,hD,hker⟩ :=
    exists_causal_hermite_family c v U N hN hU r (Nat.pos_of_ne_zero hr) hcount
  apply finrank_add_of_independent_mod hUZ D _ hker
  intro q
  obtain ⟨P,hp,he⟩ := hD q
  rw [he]
  exact Z.add_mem (by simpa only [neg_sub] using Z.neg_mem (hprim P hp)) (hNU _ (hB q))

/-- Incoming nodal hull rank, with a merely invariant containing hull W.
The data NV and the primitive defects lie in W; V itself need not be invariant. -/
theorem incoming_nodal_gain (c v : Fin s → K) (V W : Submodule K (Fin s → K))
    (N : (Fin s → K) →ₗ[K] (Fin s → K)) (hN : StrictlyCausal N) (hW : MaskInvariant c W)
    (hVW : V≤W) (hNV : ∀ w∈V, N w∈W) (r : ℕ)
    (hcount : r≤(failedNodes c v W s).card)
    (hprim : ∀ P : K[X], P.natDegree+1 ≤ 2*r →
      N (weightedEval c v P) - weightedEval c v (formalPrimitive P) ∈ W) :
    Module.finrank K V + r ≤ Module.finrank K W := by
  by_cases hr : r=0
  · simpa [hr] using Submodule.finrank_mono hVW
  obtain ⟨m,rfl,B,D,hB,hD,hker⟩ :=
    exists_causal_hermite_family c v W N hN hW r (Nat.pos_of_ne_zero hr) hcount
  apply finrank_add_of_independent_mod hVW B hB
  intro q hq
  apply hker
  obtain ⟨P,hp,he⟩ := hD q
  rw [he]
  exact W.add_mem (by simpa only [neg_sub] using W.neg_mem (hprim P hp)) (hNV _ hq)


end
end RKCert.Endpoint
