module

public import RKCert.ReviewedNative.GradedTwoClockProjectiveTransport
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! A projective bilinear fibre certificate has two separate parts:
exclude the infinity chart by a genuine unit minor, then use a checked
polynomial Bezout identity on the affine chart. All quotient-ring maps
are valid without a claim of irreducibility or squarefreeness. -/
namespace RKResearch.Certified.ProjectiveBilinearCover
open SmallProjectiveCubicCut GradedPathHeight.MiddlePencil Polynomial
open scoped BigOperators

variable {D E : Type*} [CommRing D] [CommRing E]

def biMap (f : D→+*E) (b : Bi D) : Bi E := ⟨f b.zz,f b.xz,f b.zx,f b.xx⟩
def lineA (b : Bi D) (p : Pair D) : D := b.zz*p.z+b.xz*p.x
def lineB (b : Bi D) (p : Pair D) : D := b.zx*p.z+b.xx*p.x
def lineDet (b c : Bi D) (p : Pair D) : D := lineA b p*lineB c p-lineB b p*lineA c p
def linePair (b : Bi D) (p : Pair D) : Pair D := ⟨-lineA b p,lineB b p⟩

theorem bi_eval_line (b : Bi D) (p q : Pair D) :
    b.eval p q=lineA b p*q.z+lineB b p*q.x := by
  unfold Bi.eval lineA lineB
  ring

theorem bi_eval_scale_left (b : Bi D) (k : D) (p q : Pair D) :
    b.eval (scaleProjectivePair k p) q=k*b.eval p q := by
  unfold Bi.eval scaleProjectivePair
  ring

theorem line_det_zero [IsDomain D] (b c : Bi D) (p q : Pair D)
    (live : pairActive q) (hb : b.eval p q=0) (hc : c.eval p q=0) :
    lineDet b c p=0 := by
  rw [bi_eval_line] at hb hc
  change q.x≠0 ∨ q.z≠0 at live
  rcases live with qx|qz
  · apply mul_right_cancel₀ qx
    unfold lineDet
    linear_combination lineA b p*hc-lineA c p*hb
  · apply mul_right_cancel₀ qz
    unfold lineDet
    linear_combination lineB c p*hb-lineB b p*hc

noncomputable def lineDetPoly (b c : Bi D) : D[X] :=
  (C b.zz+C b.xz*X)*(C c.zx+C c.xx*X)-
    (C b.zx+C b.xx*X)*(C c.zz+C c.xz*X)

theorem line_det_poly_eval (f : D→+*E) (b c : Bi D) (x : E) :
    (lineDetPoly b c).eval₂ f x=lineDet (biMap f b) (biMap f c) ⟨x,1⟩ := by
  simp [lineDetPoly,lineDet,lineA,lineB,biMap]

theorem infinity_det_map (f : D→+*E) (b c : Bi D) :
    f (lineDet b c ⟨1,0⟩)=lineDet (biMap f b) (biMap f c) ⟨1,0⟩ := by
  simp [lineDet,lineA,lineB,biMap]

variable {F : Type*} [Field F]

/-- If one infinity minor is nonzero, every nonzero projective left
pair in a common fibre has an affine representative, and all its
linear-row determinants vanish at that representative. -/
theorem affine_left_of_bilinear {ι : Type*} (rows : ι→Bi F) (p q : Pair F)
    (plive : pairActive p) (qlive : pairActive q) (zero : ∀i,(rows i).eval p q=0)
    (infinity : ∃ i j,lineDet (rows i) (rows j) ⟨1,0⟩≠0) :
    ∃ a k : F,k≠0 ∧ p=scaleProjectivePair k ⟨a,1⟩ ∧
      (∀i,(rows i).eval ⟨a,1⟩ q=0) ∧
      ∀i j,lineDet (rows i) (rows j) ⟨a,1⟩=0 := by
  rcases affine_or_infinity p plive with h|h
  · obtain ⟨a,k,nk,fit⟩:=h
    have af (i : ι) : (rows i).eval ⟨a,1⟩ q=0 := by
      have z:=zero i
      rw [fit,bi_eval_scale_left] at z
      exact (mul_eq_zero.mp z).resolve_left nk
    exact ⟨a,k,nk,fit,af,fun i j=>line_det_zero (rows i) (rows j) _ q qlive (af i) (af j)⟩
  · obtain ⟨k,nk,fit⟩:=h
    have inf (i : ι) : (rows i).eval ⟨1,0⟩ q=0 := by
      have z:=zero i
      rw [fit,bi_eval_scale_left] at z
      exact (mul_eq_zero.mp z).resolve_left nk
    obtain ⟨i,j,bad⟩:=infinity
    exact False.elim (bad (line_det_zero (rows i) (rows j) _ q qlive (inf i) (inf j)))

/-- A live coefficient in one affine row suffices to identify the
right pair, even if the right pair itself is at infinity. -/
theorem right_pair_of_line (b : Bi F) (p q : Pair F)
    (qlive : pairActive q) (rowLive : pairActive (linePair b p)) (zero : b.eval p q=0) :
    ∃ k : F,k≠0 ∧ q=scaleProjectivePair k (linePair b p) := by
  apply pair_cross_scale qlive rowLive
  have e:=zero
  rw [bi_eval_line] at e
  change q.x*lineB b p=q.z*(-lineA b p)
  linear_combination e

/-- Pinned extended Bezout certificates can be evaluated in any
coefficient specialization, including a non-domain coefficient ring. -/
theorem eval₂_root_of_bezout {ι : Type*} (f : D→+*E) (x : E)
    (s : Finset ι) (p a : ι→D[X]) (h : D[X])
    (eq : h=∑ i∈s,a i*p i) (roots : ∀i∈s,(p i).eval₂ f x=0) :
    h.eval₂ f x=0 := by
  let e:=eval₂RingHom f x
  change e h=0
  rw [eq,map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [map_mul,show e (p i)=0 from roots i hi,mul_zero]

/-- Root coverage requires divisibility of a product of factors, not
irreducibility of the displayed factors or their quotient algebras. -/
theorem eval₂_factor_of_product_dvd {ι : Type*} (f : D→+*F) (x : F)
    (s : Finset ι) (p : ι→D[X]) (m : ι→ℕ) (h : D[X])
    (div : h∣∏ i∈s,(p i)^m i) (root : h.eval₂ f x=0) :
    ∃i∈s,(p i).eval₂ f x=0 := by
  let e:=eval₂RingHom f x
  obtain ⟨q,hq⟩:=div
  have read:=congrArg e hq
  have zero : (∏ i∈s,(e (p i))^m i)=0 := by
    simpa only [map_prod,map_pow,map_mul,show e h=0 from root,zero_mul] using read
  obtain ⟨i,hi,z⟩:=Finset.prod_eq_zero_iff.mp zero
  refine ⟨i,hi,?_⟩
  change e (p i)=0
  by_contra nz
  exact pow_ne_zero _ nz z

/-- The exact affine gcd and one unit infinity minor give a map into
the actual residue field for one root of the displayed gcd. -/
theorem affine_left_root_of_bezout {ι : Type*} (f : D→+*F) (rows : ι→Bi D)
    (p q : Pair F) (plive : pairActive p) (qlive : pairActive q)
    (zero : ∀i,(biMap f (rows i)).eval p q=0)
    (infinity : ∃i j,IsUnit (lineDet (rows i) (rows j) ⟨1,0⟩))
    (s : Finset (ι×ι)) (a : ι×ι→D[X]) (h : D[X])
    (bez : h=∑ i∈s,a i*lineDetPoly (rows i.1) (rows i.2)) :
    ∃ x k : F,k≠0 ∧ p=scaleProjectivePair k ⟨x,1⟩ ∧ h.eval₂ f x=0 ∧
      ∀i,(biMap f (rows i)).eval ⟨x,1⟩ q=0 := by
  have inf : ∃i j,lineDet (biMap f (rows i)) (biMap f (rows j)) ⟨1,0⟩≠0 := by
    obtain ⟨i,j,unit⟩:=infinity
    refine ⟨i,j,?_⟩
    rw [←infinity_det_map]
    exact (unit.map f).ne_zero
  obtain ⟨x,k,nk,fit,z,det⟩:=affine_left_of_bilinear (fun i=>biMap f (rows i)) p q plive qlive zero inf
  have root : h.eval₂ f x=0 := by
    apply eval₂_root_of_bezout f x s (fun i=>lineDetPoly (rows i.1) (rows i.2)) a h bez
    intro i _
    rw [line_det_poly_eval]
    exact det i.1 i.2
  exact ⟨x,k,nk,fit,root,z⟩

/-- The residue factor need not be irreducible: its actual root
gives the ring homomorphism from the monic quotient. -/
theorem actual_factor_map (f : D→+*F) (h : D[X]) (x : F) (root : h.eval₂ f x=0) :
    ∃ χ : AdjoinRoot h→+*F,χ (AdjoinRoot.root h)=x ∧ χ.comp (AdjoinRoot.of h)=f := by
  exact ⟨AdjoinRoot.lift f x root,AdjoinRoot.lift_root root,AdjoinRoot.lift_comp_of root⟩

end RKResearch.Certified.ProjectiveBilinearCover
