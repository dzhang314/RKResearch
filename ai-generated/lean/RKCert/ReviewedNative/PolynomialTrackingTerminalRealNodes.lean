module
public import RKCert.ReviewedNative.PolynomialTrackingTerminalPerturbation
public import RKCert.ReviewedNative.SimpleRealRootPersistence

@[expose] public section
namespace RKResearch.Certified.PolynomialTracking
open Polynomial Filter Set
open RKCert.ReviewedNative.FiniteGaussianNodalLift
open RKCert.ReviewedNative.SimpleRealRootPersistence
open scoped BigOperators Topology
noncomputable section

/-- Choose a sufficiently small positive parameter so the d residual
roots are all distinct, nonzero and strictly smaller in magnitude than
the first prescribed exterior root. -/
theorem exists_terminal_real_nodes (p e : ℕ) (hp : 3≤p) :
    ∃ t : ℝ, 0<t ∧ ∃ f : Fin (p/2)→ℝ, Function.Injective f ∧
      (∀ i, (terminalResidual p e (p/2) t).IsRoot (f i) ∧ f i≠0 ∧ |f i|<1/t) ∧
      ∀ Q : ℝ[X], Q.natDegree<p/2 →
        terminalFunctional p e t (terminalResidual p e (p/2) t*Q)=0 := by
  classical
  let P := terminalResidual p e (p/2) 0
  have ⟨hm,hd⟩ := terminalResidual_spec p e (p/2) 0
  obtain ⟨hs,hn,hz⟩ := terminalResidual_zero_roots p e hp
  have hcard : P.roots.toFinset.card=p/2 := by
    rw [Multiset.toFinset_card_of_nodup hn,←hs.natDegree_eq_card_roots]
    exact hd
  let E : P.roots.toFinset ≃ Fin (p/2) := Finset.equivFinOfCardEq hcard
  let r : Fin (p/2)→ℝ := fun i=> (E.symm i).val
  have hi : Function.Injective r := Subtype.val_injective.comp E.symm.injective
  have hr (i : Fin (p/2)) : P.IsRoot (r i) := by
    apply (mem_roots hm.ne_zero).mp
    exact Multiset.mem_toFinset.mp (E.symm i).property
  have h0 (i : Fin (p/2)) : r i≠0 := by
    intro he
    have h := hr i
    rw [he] at h
    exact hz h
  obtain ⟨hc,ho⟩ := terminalResidual_local p e (p/2) (by omega)
  obtain ⟨ε,hε,hroot⟩ := preserve_simple_roots
    (terminalResidual p e (p/2)) 0 r hm.ne_zero hn hi hr h0 hc
  let B : ℝ := 1+ε+∑ i,|r i|
  have hB : 0<B := by
    dsimp [B]
    have := Finset.sum_nonneg (fun i (_ : i∈Finset.univ) => abs_nonneg (r i))
    linarith
  have hev := hroot.and ho
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hev
  let t := min δ (1/B)/2
  have ht : 0<t := div_pos (lt_min hδ (one_div_pos.mpr hB)) (by norm_num)
  have htd : t<δ := by
    dsimp [t]; linarith [min_le_left δ (1/B)]
  have htB : t<1/B := by
    dsimp [t]; linarith [min_le_right δ (1/B),one_div_pos.mpr hB]
  have htb : t∈Metric.ball (0:ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht]
    exact htd
  obtain ⟨⟨f,hf,hfr⟩,hort⟩ := hball htb
  refine ⟨t,ht,f,hf,?_,hort⟩
  intro i
  obtain ⟨hh,hrr,hne⟩ := hfr i
  refine ⟨hrr,hne,?_⟩
  have hsum : |r i|≤∑ j,|r j| :=
    Finset.single_le_sum (fun j _=>abs_nonneg (r j)) (Finset.mem_univ i)
  have habs : |f i|<B := by
    rw [abs_lt]
    have hl := hh.1
    have hu := hh.2
    constructor <;> dsimp [B] <;> linarith [neg_abs_le (r i),le_abs_self (r i)]
  have hB' : B<1/t := by
    apply (lt_div_iff₀ ht).mpr
    have h := (lt_div_iff₀ hB).mp htB
    rwa [mul_comm]
  exact habs.trans hB'

/-- The signed exterior factors differ from their monic nodal
polynomial only by a nonzero scalar. -/
theorem terminalWeight_factor (e : ℕ) (t : ℝ) (ht : t≠0) :
    terminalWeight e t =
      C (∏ j : Fin e, t/((j.val+1:ℕ):ℝ)) *
        (X*∏ j : Fin e, (X-C (-((j.val+1:ℕ):ℝ)/t))) := by
  have he (j : ℕ) : (1+C (t/((j+1:ℕ):ℝ))*X : ℝ[X]) =
      C (t/((j+1:ℕ):ℝ))*(X-C (-((j+1:ℕ):ℝ)/t)) := by
    rw [mul_sub,←map_mul]
    have hh : t/((j+1:ℕ):ℝ)*(-((j+1:ℕ):ℝ)/t) = -1 := by
      field_simp [ht] <;> ring
    rw [hh,map_neg,map_one,sub_neg_eq_add,add_comm]
  rw [terminalWeight,←Fin.prod_univ_eq_prod_range]
  simp_rw [he,Finset.prod_mul_distrib,←map_prod]
  ring

/-- All-order real signed terminal quadrature; the origin is included
among the 1+e+floor(p/2) distinct nodes. -/
theorem exists_terminal_quadrature (p e : ℕ) (hp : 3≤p) :
    ∃ S : Finset ℝ, 0∈S ∧ S.card=1+e+p/2 ∧
      ExactRule (truncMass p) S id (cardinalMass (truncMass p) S id) (e+2*(p/2)) := by
  classical
  obtain ⟨t,ht,f,hf,hr,ho⟩ := exists_terminal_real_nodes p e hp
  let g : Fin e→ℝ := fun j=> -((j.val+1:ℕ):ℝ)/t
  have hg : Function.Injective g := by
    intro i j h
    apply Fin.ext
    have h' := congrArg (fun x : ℝ=>x*t) h
    simp only [g,div_mul_cancel₀ _ ht.ne'] at h'
    have h'' : i.val+1=j.val+1 := by exact_mod_cast (neg_injective h')
    omega
  let T := Finset.univ.image f
  let E := Finset.univ.image g
  have tc : T.card=p/2 := by simp [T,Finset.card_image_of_injective _ hf]
  have ec : E.card=e := by simp [E,Finset.card_image_of_injective _ hg]
  have ht0 : (0:ℝ)∉T := by
    intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    exact (hr i).2.1 hi
  have hgneg (j : Fin e) : g j<0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) ht
  have he0 : (0:ℝ)∉E := by
    intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    exact (hgneg i).ne hi
  have dis : Disjoint E T := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp hy
    have hb := (hr i).2.2
    rw [he,abs_of_neg (hgneg j)] at hb
    have hh : 1/t≤ -g j := by
      dsimp [g]
      rw [neg_div,neg_neg]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le j.val)) ht.le
    exact (not_lt_of_ge hh) hb
  let S := insert 0 (E∪T)
  have sc : S.card=1+e+p/2 := by
    change (insert 0 (E∪T)).card=1+e+p/2
    rw [Finset.card_insert_of_notMem (by simpa [he0,ht0]),
      Finset.card_union_of_disjoint dis,ec,tc]
    omega
  let P := terminalResidual p e (p/2) t
  have ⟨pm,pd⟩ := terminalResidual_spec p e (p/2) t
  have hP : P=Lagrange.nodal T id := by
    apply monic_eq_nodal T id (fun _ _ _ _ h=>h) P pm (pd.trans tc.symm)
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact (hr j).1
  have factor : terminalWeight e t * P =
      C (∏ j : Fin e, t/((j.val+1:ℕ):ℝ)) * Lagrange.nodal S id := by
    rw [terminalWeight_factor e t ht.ne',hP,Lagrange.nodal_insert_eq_nodal (by simpa [he0,ht0]),
      Lagrange.nodal_eq,Lagrange.nodal_eq,Finset.prod_union dis]
    simp only [id_eq,C_0,sub_zero]
    rw [show (∏ x ∈ E, (X-C x))=∏ j : Fin e,(X-C (g j)) by
      exact Finset.prod_image (fun i _ j _ h=>hg h)]
    dsimp [g]; ring
  have hnz : (∏ j : Fin e,t/((j.val+1:ℕ):ℝ))≠0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _=>div_ne_zero ht.ne' (by positivity))
  refine ⟨S,Finset.mem_insert_self _ _,sc,?_⟩
  apply exact_of_nodal_annihilation _ _ _ (fun _ _ _ _ h=>h)
  intro Q hQ
  have hq : Q.natDegree<p/2 := by rw [sc] at hQ;omega
  have h := ho Q hq
  rw [terminalFunctional,weighted_apply,←mul_assoc,factor,mul_assoc,
    ←Polynomial.smul_eq_C_mul,map_smul,smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hnz

end
end RKResearch.Certified.PolynomialTracking
