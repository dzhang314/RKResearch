module

public import RKCert.ReviewedNative.DIRK11RealPhysicalClocks

@[expose] public section

/-! The real literal weight and mass vectors are fixed by cardinal
interpolation at the actual nodes. Pure and ghost moments are proved
against these definitions before any nonzero mass guard is supplied. -/
namespace RKResearch.Certified.Graded.DualMoment11.FourSample.Physical13

open RealInterval.IntegerTrace Polynomial
open Jacobi Jacobi.Reverse13
open scoped Polynomial Matrix BigOperators

noncomputable def cardinalMass {n : ℕ} (u : Fin n→ℝ) (L : ℝ[X] →ₗ[ℝ] ℝ) : Fin n→ℝ :=
  fun i => L (Lagrange.basis Finset.univ u i)

theorem cardinal_spec {n : ℕ} (u : Fin n→ℝ) (L : ℝ[X] →ₗ[ℝ] ℝ)
    (inj : Function.Injective u) {Q : ℝ[X]} (h : Q.natDegree<n) :
    (∑ i, cardinalMass u L i*Q.eval (u i))=L Q := by
  have dg : Q.degree<(n:WithBot ℕ) :=
    (degree_le_of_natDegree_le (le_rfl : Q.natDegree≤Q.natDegree)).trans_lt (WithBot.coe_lt_coe.mpr h)
  have eq : Q=Lagrange.interpolate Finset.univ u (fun i => Q.eval (u i)) :=
    Lagrange.eq_interpolate inj.injOn (by simpa using dg)
  conv_rhs => rw [eq]
  rw [Lagrange.interpolate_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [cardinalMass,←smul_eq_C_mul,map_smul,smul_eq_mul,mul_comm]

theorem quad_place {n : ℕ} (s : Fin n↪Stage) (w : Fin n→ℝ) (t : Vec) (Q : ℝ[X]) :
    quad (place s w) t Q=∑ j, w j*Q.eval (t (s j)) := by
  change dot (place s w) (fun j => Q.eval (t j))=_
  exact dot_place _ _ _

theorem ghost_pure_ne (i : Fin 5) (j : Fin 7) : pure7 j≠ghosts i := by decide +kernel +revert
theorem unknown_pure_ne (i : Fin 6) (j : Fin 6) : pure6 j≠unknown i := by decide +kernel +revert
theorem dirty_ne_pure (i : Fin 7) : pure7 i≠11 := by decide +kernel +revert
theorem dirty_ne_unknown (i : Fin 6) : unknown i≠11 := by decide +kernel +revert
theorem origin_ne_ghost (i : Fin 5) : ghosts i≠12 := by decide +kernel +revert
theorem origin_ne_pure (i : Fin 6) : pure6 i≠12 := by decide +kernel +revert
theorem ghost_ne_dirty (i : Fin 5) : ghosts i≠11 := by decide +kernel +revert

theorem ghost_unknown (i : Fin 5) :
    unknown ⟨i.val,i.isLt.trans (by decide : 5<6)⟩=ghosts i := by
  unfold unknown
  exact dite_eq_left i.isLt

theorem cover_indices (i : Stage) :
    i=12 ∨ i=11 ∨ (∃ j, pure6 j=i) ∨ (∃ j, ghosts j=i) := by decide +kernel +revert

theorem pure_index {i : Stage} (h : i≠12) (hp : i∈Set.range pure7) : i∈Set.range pure6 := by
  obtain ⟨j,rfl⟩ := hp
  have hj : j.val<6 := by
    by_contra! e
    have v : j=6 := Fin.ext (by have := j.isLt; omega)
    subst j
    exact h rfl
  exact ⟨⟨j.val,hj⟩,rfl⟩

private theorem unknown_pair (i j : Fin 6) (h : i≠j) :
    ¬samePair (unknown i) (unknown j) := by decide +kernel +revert
theorem pure_pair (i j : Fin 6) (h : i≠j) :
    ¬samePair (pure6 i) (pure6 j) := by decide +kernel +revert
theorem ghost_pair (i j : Fin 5) (h : i≠j) :
    ¬samePair (ghosts i) (ghosts j) := by decide +kernel +revert

theorem unknown_inj {x : Contact.Inputs} (n : OrdinaryNodes x) (dom : Contact.Sweep.Domain x) :
    Function.Injective (ts n∘unknown) := by
  intro i j e
  by_contra h
  exact physical_clocks_separate n dom _ _ (unknown_pair i j h) e

noncomputable def w {x : Contact.Inputs} (n : OrdinaryNodes x) : Vec :=
  place pure7 (cardinalMass (ts n∘pure7) integral01)

theorem w_off {x : Contact.Inputs} (n : OrdinaryNodes x) (i : Stage) (h : i∉Set.range pure7) :
    w n i=0 := place_off _ _ _ h

theorem w_ghost {x : Contact.Inputs} (n : OrdinaryNodes x) (j : Fin 5) :
    w n (ghosts j)=0 :=
  w_off n _ (fun ⟨i,e⟩ => ghost_pure_ne j i e)

theorem w_dirty {x : Contact.Inputs} (n : OrdinaryNodes x) : w n 11=0 :=
  w_off n _ (fun ⟨i,e⟩ => dirty_ne_pure i e)

theorem pure_low {x : Contact.Inputs} (n : OrdinaryNodes x) (dom : Contact.Sweep.Domain x)
    (k : ℕ) (hk : k<7) : quad (w n) (ts n) (X^k)=integral01 (X^k) := by
  unfold w
  rw [quad_place]
  have e : Function.Injective (ts n∘pure7) := by rw [pure_alignment n dom]; exact n.pure_inj dom
  exact cardinal_spec _ _ e ((natDegree_X_pow_le _).trans_lt hk)

noncomputable def aMass (x : Contact.Inputs) :=
  ((deltaSource x).eval x.a-Contact.epsilon x*(hclock x.z).eval x.a)/(Contact.Gamma x).eval x.a

noncomputable def known {x : Contact.Inputs} (n : OrdinaryNodes x) : Vec :=
  fun i => if i=8 then w n i*aMass x
    else if 1 ≤ i.val ∧ i.val≤4 then w n i*(polyIn0 x).eval (xs n i)
    else 0

noncomputable def ghostExtra {x : Contact.Inputs} (n : OrdinaryNodes x) : Fin 6→ℝ :=
  cardinalMass (ts n∘unknown) (-quad (known n) (ts n))

noncomputable def masses {x : Contact.Inputs} (n : OrdinaryNodes x) : Vec :=
  known n + place unknown (ghostExtra n)

theorem mass_known {x : Contact.Inputs} (n : OrdinaryNodes x) (i : Stage) (h : i∉Set.range unknown) :
    masses n i=known n i := by simp [masses,place_off _ _ _ h]

theorem mass_pure {x : Contact.Inputs} (n : OrdinaryNodes x) (i : Fin 6) :
    masses n (pure6 i)=known n (pure6 i) :=
  mass_known n _ (fun ⟨j,e⟩ => unknown_pure_ne j i e.symm)

theorem mass_dirty {x : Contact.Inputs} (n : OrdinaryNodes x) : masses n 11=0 := by
  rw [mass_known n 11 (fun ⟨j,e⟩ => dirty_ne_unknown j e)]
  simp [known,show ((11:Stage):ℕ)=11 from rfl]

private theorem known_ghost_index (j : Fin 5) :
    ghosts j≠8 ∧ ¬(1 ≤ (ghosts j).val ∧ (ghosts j).val≤4) := by decide +kernel +revert

theorem mass_ghost {x : Contact.Inputs} (n : OrdinaryNodes x) (j : Fin 5) :
    masses n (ghosts j)=ghostExtra n ⟨j.val,j.isLt.trans (by decide : 5<6)⟩ := by
  let jj : Fin 6 := ⟨j.val,j.isLt.trans (by decide : 5<6)⟩
  have eq : unknown jj=ghosts j := ghost_unknown j
  have h := known_ghost_index j
  change known n (ghosts j)+place unknown (ghostExtra n) (ghosts j)=ghostExtra n jj
  have zz : known n (ghosts j)=0 := by unfold known; rw [ite_eq_right h.1,ite_eq_right h.2]
  rw [zz,zero_add,←eq,place_on]

theorem ghost_low {x : Contact.Inputs} (n : OrdinaryNodes x) (dom : Contact.Sweep.Domain x)
    (k : ℕ) (hk : k<6) : quad (masses n) (ts n) (X^k)=0 := by
  have g := cardinal_spec (ts n∘unknown) (-quad (known n) (ts n))
    (unknown_inj n dom) (Q:=X^k) ((natDegree_X_pow_le _).trans_lt hk)
  have eq : quad (masses n) (ts n) (X^k) =
      quad (known n) (ts n) (X^k)+quad (place unknown (ghostExtra n)) (ts n) (X^k) := by
    simp only [quad_apply,masses,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  rw [eq,quad_place]
  change _+(∑ j,cardinalMass (ts n∘unknown) (-quad (known n) (ts n)) j*(X^k).eval ((ts n∘unknown) j))=_
  rw [g]
  simp

/-- Only the two literal nonvanishing guards are separate from the
actual cardinal construction and the clock separation proof. -/
structure MassLive {x : Contact.Inputs} (n : OrdinaryNodes x) where
  bLive : ∀ j : Fin 6, w n (pure6 j)≠0
  gLive : ∀ j : Fin 5, masses n (ghosts j)≠0

noncomputable def massGeometry {x : Contact.Inputs} (n : OrdinaryNodes x) (dom : Contact.Sweep.Domain x)
    (live : MassLive n) : SupportGeometry (w n) (masses n) (ts n) (12:Stage) where
  pure := pure6
  ghost := ghosts
  dirty := 11
  pureWeight j := isUnit_iff_ne_zero.mpr (live.bLive j)
  pureGap i j h := isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr
    (physical_clocks_separate n dom _ _ (pure_pair i j h)))
  ghostWeight j := isUnit_iff_ne_zero.mpr (live.gLive j)
  ghostGap i j h := isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr
    (physical_clocks_separate n dom _ _ (ghost_pair i j h)))
  ghostDirty := ghost_ne_dirty
  dirtyG := mass_dirty n
  bOutside i notO np := w_off n i (fun e => np (pure_index notO e))
  cover := cover_indices

end RKResearch.Certified.Graded.DualMoment11.FourSample.Physical13

#print axioms RKResearch.Certified.Graded.DualMoment11.FourSample.Physical13.pure_low
#print axioms RKResearch.Certified.Graded.DualMoment11.FourSample.Physical13.ghost_low
