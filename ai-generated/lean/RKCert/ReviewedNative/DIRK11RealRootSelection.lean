module

public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-! Compact closed-graph selection for consecutive real root brackets.
No implicit-function or differentiation theorem is needed for this step. -/
namespace RKResearch.Certified.Graded.DualMoment11.Branch

open Set

/-- A unique zero in a fixed compact bracket depends continuously on its
parameters when the defining equation is jointly continuous there. -/
theorem continuous_root_selection {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    (f : X×Y → ℝ) (hf : Continuous f)
    (h : ∀ x : X, ∃! y : Y, f (x,y)=0) :
    ∃ g : X → Y, Continuous g ∧ ∀ x, f (x,g x)=0 := by
  classical
  let g : X → Y := fun x => (h x).exists.choose
  have hg (x : X) : f (x,g x)=0 := (h x).exists.choose_spec
  refine ⟨g,continuous_of_isClosed_graph ?_,hg⟩
  have graph : g.graph = {z : X×Y | f z=0} := by
    ext v
    change (g v.1=v.2) ↔ f v=0
    constructor
    · intro e
      have he := hg v.1
      rw [e] at he
      exact he
    · exact fun e => (h v.1).unique (hg v.1) e
  rw [graph]
  exact isClosed_eq hf continuous_const

/-- A compact-interval zero-selection input from strict endpoint signs
and uniqueness alone. Direct interval certificates can prove uniqueness
by a signed divided difference, without a calculus API. -/
theorem unique_in_bracket {X : Type*} [TopologicalSpace X] (l u : ℝ)
    (lu : l<u) (f : X→ℝ→ℝ) (hf : Continuous (fun v : X×Icc l u => f v.1 v.2))
    (signs : ∀ x, f x l * f x u < 0)
    (unique : ∀ x y z, y∈Icc l u → z∈Icc l u → f x y=0 → f x z=0 → y=z) :
    ∀ x : X, ∃! y : Icc l u, f x y=0 := by
  intro x
  have cont : ContinuousOn (f x) (Icc l u) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hf.comp (continuous_const.prodMk continuous_id)
  have haveRoot : ∃ y∈Icc l u, f x y=0 := by
    rcases mul_neg_iff.mp (signs x) with ⟨hl,hu⟩ | ⟨hl,hu⟩
    · exact intermediate_value_Icc' lu.le cont ⟨hu.le,hl.le⟩
    · exact intermediate_value_Icc lu.le cont ⟨hl.le,hu.le⟩
  obtain ⟨y,hy,eq⟩  := haveRoot
  exact ⟨⟨y,hy⟩,eq,fun j e => Subtype.ext (unique x _ _ j.property hy e eq)⟩

/-- The output of three triangular real root solves is continuous, so
opposite signs of the final contact at the two parameter endpoints
supply an exact simultaneous real branch. -/
theorem exists_triangular_contact
    (zl zu al au pl pu rl ru : ℝ) (hz : zl<zu)
    (fa : Icc zl zu × Icc al au → ℝ)
    (fp : (Icc zl zu × Icc al au) × Icc pl pu → ℝ)
    (fr : ((Icc zl zu × Icc al au) × Icc pl pu) × Icc rl ru → ℝ)
    (G : ((Icc zl zu × Icc al au) × Icc pl pu) × Icc rl ru → ℝ)
    (ca : Continuous fa) (cp : Continuous fp) (cr : Continuous fr) (cg : Continuous G)
    (ra : ∀ z, ∃! a, fa (z,a)=0)
    (rp : ∀ z, ∃! p, fp (z,p)=0)
    (rr : ∀ z, ∃! r, fr (z,r)=0)
    (left : ∀ (z : Icc zl zu) a p r, (z:ℝ)=zl → fa (z,a)=0 → fp ((z,a),p)=0 →
      fr (((z,a),p),r)=0 → G (((z,a),p),r)<0)
    (right : ∀ (z : Icc zl zu) a p r, (z:ℝ)=zu → fa (z,a)=0 → fp ((z,a),p)=0 →
      fr (((z,a),p),r)=0 → 0<G (((z,a),p),r)) :
    ∃ (z : Icc zl zu) (a : Icc al au) (p : Icc pl pu) (r : Icc rl ru), (z:ℝ)∈Ioo zl zu ∧ fa (z,a)=0 ∧ fp ((z,a),p)=0 ∧
      fr (((z,a),p),r)=0 ∧ G (((z,a),p),r)=0 := by
  classical
  obtain ⟨a,ac,ha⟩ := continuous_root_selection fa ca ra
  obtain ⟨p,pc,hp⟩ := continuous_root_selection fp cp rp
  obtain ⟨r,rc,hr⟩ := continuous_root_selection fr cr rr
  let f₁ : Icc zl zu → Icc zl zu × Icc al au := fun z => (z,a z)
  let f₂ : Icc zl zu → (Icc zl zu × Icc al au) × Icc pl pu := fun z => (f₁ z,p (f₁ z))
  let f₃ : Icc zl zu → ((Icc zl zu × Icc al au) × Icc pl pu) × Icc rl ru :=
    fun z => (f₂ z,r (f₂ z))
  have hc₁ : Continuous f₁ := continuous_id.prodMk ac
  have hc₂ : Continuous f₂ := hc₁.prodMk (pc.comp hc₁)
  have hc₃ : Continuous f₃ := hc₂.prodMk (rc.comp hc₂)
  let g : ℝ → ℝ := fun z => if h : z∈Icc zl zu then G (f₃ ⟨z,h⟩) else 0
  have eval_g (z : Icc zl zu) : g z=G (f₃ z) := by
    unfold g
    rw [dite_eq_left z.property]
  have gcont : ContinuousOn g (Icc zl zu) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : (Icc zl zu).domRestrict g = fun z => G (f₃ z) :=
      funext eval_g
    rw [hfun]
    exact cg.comp hc₃
  let u : Icc zl zu := ⟨zl,⟨le_rfl,hz.le⟩⟩
  let v : Icc zl zu := ⟨zu,⟨hz.le,le_rfl⟩⟩
  have gl : g zl<0 := (eval_g u).trans_lt
    (left u (a u) (p (f₁ u)) (r (f₂ u)) rfl (ha u) (hp (f₁ u)) (hr (f₂ u)))
  have gu : 0<g zu := (right v (a v) (p (f₁ v)) (r (f₂ v)) rfl
    (ha v) (hp (f₁ v)) (hr (f₂ v))).trans_le (eval_g v).symm.le
  obtain ⟨z,zm,eq⟩ := intermediate_value_Icc hz.le gcont
    (show (0:ℝ)∈Icc (g zl) (g zu) from ⟨gl.le,gu.le⟩)
  let Z : Icc zl zu := ⟨z,zm⟩
  refine ⟨Z,a Z,p (f₁ Z),r (f₂ Z),⟨lt_of_le_of_ne zm.1 ?_,lt_of_le_of_ne zm.2 ?_⟩,
    ha Z,hp (f₁ Z),hr (f₂ Z),(eval_g Z).symm.trans eq⟩
  · intro e; change zl=z at e; rw [←e] at eq; exact gl.ne eq
  · intro e; change z=zu at e; rw [e] at eq; exact gu.ne' eq

end RKResearch.Certified.Graded.DualMoment11.Branch

#print axioms RKResearch.Certified.Graded.DualMoment11.Branch.exists_triangular_contact
