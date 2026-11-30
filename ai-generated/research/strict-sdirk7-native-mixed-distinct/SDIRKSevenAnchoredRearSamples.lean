module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Four-site anchored seam and one three-sample mixed-phase exclusion -/
namespace RKResearch.Certified.SDIRKSeven.Anchored

open scoped BigOperators

variable {K : Type*} [Field K]

/-- Quadratic interpolation at a center from three rear reads. No distinctness
is assumed by the definition; every cancellation lemma earns its own guards. -/
def rearEval (r : Fin 3 → K) (c : K) (f : Fin 3 → K) : K :=
  f 0*((c-r 1)*(c-r 2))/((r 0-r 1)*(r 0-r 2))+
  f 1*((c-r 0)*(c-r 2))/((r 1-r 0)*(r 1-r 2))+
  f 2*((c-r 0)*(c-r 1))/((r 2-r 0)*(r 2-r 1))

def rearDen (r : Fin 3 → K) (i : Fin 3) : K :=
  if i=0 then (r 0-r 1)*(r 0-r 2) else
  if i=1 then (r 1-r 0)*(r 1-r 2) else (r 2-r 0)*(r 2-r 1)

def rearNodal (r : Fin 3 → K) (c : K) : K := (c-r 0)*(c-r 1)*(c-r 2)

/-- Offset between two degree-seven cardinal numerators at the s=2
anchor, expressed by the corresponding four-site quadrature masses. -/
def rearOffset (r : Fin 3 → K) (c o : K) (w : Fin 3 → K) (i : Fin 3) : K :=
  (r i-o)*(r i-c)*rearDen r i*w i

def centerOffset (r : Fin 3 → K) (c o wc : K) : K :=
  (c-o)*rearNodal r c*wc

/-- The two four-site paid moments remove the extra anchor-origin factor
in the rear-offset sum. The center weight or affine read may vanish. -/
theorem paid_four_site_seam
    (r : Fin 3 → K) (w k g ell : Fin 3 → K) (c o wc gc ec m : K)
    (hG : wc*gc + ∑ i : Fin 3,w i*g i=0)
    (hK : (∑ i : Fin 3,(r i-c)*(w i*k i))=0)
    (haff : ∀ i,ell i=ec+m*(r i-c))
    (hδ : ∀ i,g i+ell i*k i=0) :
    ec*(∑ i : Fin 3,(r i-o)*(w i*k i))=(c-o)*(wc*gc) := by
  have gr (i : Fin 3) : w i*g i= -(ec*(w i*k i)+m*((r i-c)*(w i*k i))) := by
    have h := hδ i
    rw [haff i] at h
    linear_combination w i*h
  have hg : (∑ i : Fin 3,w i*g i)=
      -(ec*(∑ i : Fin 3,w i*k i)+m*(∑ i : Fin 3,(r i-c)*(w i*k i))) := by
    simp only [gr,Finset.sum_neg_distrib,Finset.sum_add_distrib,Finset.mul_sum]
  have hgc : ec*(∑ i : Fin 3,w i*k i)=wc*gc := by
    rw [hg,hK,mul_zero,add_zero] at hG
    linear_combination -hG
  have hshift : (∑ i : Fin 3,(r i-o)*(w i*k i))=(c-o)*(∑ i : Fin 3,w i*k i) := by
    calc
      _ = (∑ i : Fin 3,(r i-c)*(w i*k i))+(c-o)*(∑ i : Fin 3,w i*k i) := by
        rw [Finset.mul_sum,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [hK,zero_add]
  rw [hshift,mul_left_comm,hgc]

set_option maxHeartbeats 1800000 in
theorem rearEval_offsets (r : Fin 3 → K) (hr : Function.Injective r)
    (w k : Fin 3 → K) (c o : K) :
    rearEval r c (fun i => k i*rearOffset r c o w i)=
      -(rearNodal r c)*(∑ i : Fin 3,(r i-o)*(w i*k i)) := by
  have hn {i j : Fin 3} (h : i≠j) : r i-r j≠0 := sub_ne_zero.mpr (fun e => h (hr e))
  have n01 := hn (show (0:Fin 3)≠1 by decide)
  have n02 := hn (show (0:Fin 3)≠2 by decide)
  have n10 := hn (show (1:Fin 3)≠0 by decide)
  have n12 := hn (show (1:Fin 3)≠2 by decide)
  have n20 := hn (show (2:Fin 3)≠0 by decide)
  have n21 := hn (show (2:Fin 3)≠1 by decide)
  norm_num [rearEval,rearOffset,rearDen,rearNodal,Fin.sum_univ_three]
  field_simp [n01,n02,n10,n12,n20,n21]; ring

/-- The constant term of the fourth-read equation vanishes at the formal
s=2 anchor. Only the literal center and the three rear sites are sampled. -/
theorem anchored_constant_seam
    (r : Fin 3 → K) (hr : Function.Injective r)
    (w k g ell : Fin 3 → K) (c o wc gc ec m : K)
    (hG : wc*gc + ∑ i : Fin 3,w i*g i=0)
    (hK : (∑ i : Fin 3,(r i-c)*(w i*k i))=0)
    (haff : ∀ i,ell i=ec+m*(r i-c))
    (hδ : ∀ i,g i+ell i*k i=0) :
    ec*rearEval r c (fun i => k i*rearOffset r c o w i)+
      gc*centerOffset r c o wc=0 := by
  rw [rearEval_offsets r hr]
  unfold centerOffset
  linear_combination -(rearNodal r c)*paid_four_site_seam r w k g ell c o wc gc ec m hG hK haff hδ

/-- The head pair's monic polynomial at the mathematical anchor, never
evaluated at its hypothetical roots. -/
def anchorPoly (x : K) : K := x^2-4*x+2

def frontSlope (B d η x : K) : K := B+d*(x-1)-η*anchorPoly x

def slopeSamples (k V : Fin 3 → K) (η : K) : Fin 3 → K := fun i => k i*(V i+η)

def seamAlpha (r k : Fin 3 → K) (c ec gc : K) : K := ec*rearEval r c k+gc

def seamBeta (r k V : Fin 3 → K) (c ec gc vc : K) : K :=
  ec*rearEval r c (fun i => k i*V i)+gc*vc

def sampleDet (u v f : Fin 3 → K) : K :=
  u 0*(v 1*f 2-v 2*f 1)-u 1*(v 0*f 2-v 2*f 0)+u 2*(v 0*f 1-v 1*f 0)

private theorem sampleDet_of_rear_relation
    (u v f : Fin 3 → K) (t σ : K) (ht : t≠0)
    (h : ∀ i,t*f i=σ*(u i+t*v i)) :
    sampleDet u v f=0 := by
  have eq : (fun i => t*f i)=(fun i => σ*(u i+t*v i)) := funext h
  have M : t*sampleDet u v f=sampleDet u v (fun i => t*f i) := by
    unfold sampleDet
    ring
  rw [eq] at M
  have Z : sampleDet u v (fun i => σ*(u i+t*v i))=0 := by unfold sampleDet; ring
  rw [Z] at M
  exact (mul_eq_zero.mp M).resolve_left ht

set_option maxHeartbeats 1800000 in
/-- Reusable exclusion after the true front read and rear fourth read are
written in the anchored coordinates. No synthetic s=2 clock, no division
by the affine fourth read, and no assumption on σ are used in this join. -/
theorem no_anchored_distinct_samples
    (r k U V : Fin 3 → K) (c ec gc ac vc B d t η σ : K)
    (ht : t≠0)
    (ha : ec*rearEval r c U+gc*ac=0)
    (hfour : ec*rearEval r c (fun i => U i+t*slopeSamples k V η i)+
      gc*(ac+t*(vc+η))=0)
    (hreads : ∀ i,t*frontSlope B d η (r i)=σ*(U i+t*slopeSamples k V η i))
    (hα : seamAlpha r k c ec gc≠0)
    (gate : let q := -(seamBeta r k V c ec gc vc)/seamAlpha r k c ec gc
      sampleDet U (slopeSamples k V q) (fun i => frontSlope B d q (r i))≠0) :
    False := by
  have h : t*(seamAlpha r k c ec gc*η+seamBeta r k V c ec gc vc)=0 := by
    unfold seamAlpha seamBeta
    unfold rearEval at hfour ha ⊢
    unfold slopeSamples at hfour
    linear_combination hfour-ha
  have hj := (mul_eq_zero.mp h).resolve_left ht
  have hη : η= -(seamBeta r k V c ec gc vc)/seamAlpha r k c ec gc := by
    apply (eq_div_iff hα).mpr
    linear_combination hj
  have z := sampleDet_of_rear_relation U (slopeSamples k V η)
    (fun i => frontSlope B d η (r i)) t σ ht hreads
  rw [hη] at z
  exact gate z

/-- Three real polynomial coefficients rather than an arbitrary vector of
eight putative seed values. -/
def quadValue (p : Fin 3 → K) (x : K) : K := p 0+p 1*x+p 2*x^2

private theorem quadValue_eq_of_three (p q : Fin 3 → K) (x y z : K)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (hx : quadValue p x=quadValue q x) (hy : quadValue p y=quadValue q y)
    (hz : quadValue p z=quadValue q z) (u : K) :
    quadValue p u=quadValue q u := by
  unfold quadValue at *
  have exy : (x-y)*((p 1-q 1)+(p 2-q 2)*(x+y))=0 := by
    linear_combination hx-hy
  have exz : (x-z)*((p 1-q 1)+(p 2-q 2)*(x+z))=0 := by
    linear_combination hx-hz
  have fxy := (mul_eq_zero.mp exy).resolve_left (sub_ne_zero.mpr hxy)
  have fxz := (mul_eq_zero.mp exz).resolve_left (sub_ne_zero.mpr hxz)
  have e₂ : (p 2-q 2)*(y-z)=0 := by linear_combination fxy-fxz
  have h₂ : p 2=q 2 := sub_eq_zero.mp ((mul_eq_zero.mp e₂).resolve_right (sub_ne_zero.mpr hyz))
  have h₁ : p 1=q 1 := by rw [h₂,sub_self,zero_mul,add_zero,sub_eq_zero] at fxy; exact fxy
  have h₀ : p 0=q 0 := by rw [h₂,h₁] at hx; exact add_right_cancel (add_right_cancel hx)
  rw [h₀,h₁,h₂]

/-- A true head at 1 and the two genuine distinct pair roots determine the
entire anchored seed numerator. Neither synthetic P₂ root nor an (s−3)
division appears. The two variable-site reads use t=s−2. -/
theorem literal_front_anchor
    (p : Fin 3 → K) (x y t η B d : K) (h1x : 1≠x) (h1y : 1≠y) (hxy : x≠y)
    (hx : anchorPoly x+t=0) (hy : anchorPoly y+t=0)
    (h0 : quadValue p 1=t*(B+η))
    (hpx : quadValue p x=t*(B+d*(x-1)+t*η))
    (hpy : quadValue p y=t*(B+d*(y-1)+t*η)) (u : K) :
    quadValue p u=t*frontSlope B d η u := by
  let q : Fin 3 → K := fun i => if i=0 then t*(B-d-2*η) else
    if i=1 then t*(d+4*η) else -t*η
  have form (w : K) : quadValue q w=t*frontSlope B d η w := by
    norm_num [quadValue,q,frontSlope,anchorPoly]
    ring
  rw [← form u]
  apply quadValue_eq_of_three p q 1 x y h1x h1y hxy _ _ _ u
  · rw [form,h0]
    unfold frontSlope anchorPoly
    ring
  · rw [form,hpx]
    unfold frontSlope
    linear_combination t*η*hx
  · rw [form,hpy]
    unfold frontSlope
    linear_combination t*η*hy

set_option maxHeartbeats 1800000 in
theorem rearEval_quadratic (p r : Fin 3 → K) (hr : Function.Injective r) (c : K) :
    rearEval r c (fun i => quadValue p (r i))=quadValue p c := by
  have hn {i j : Fin 3} (h : i≠j) : r i-r j≠0 := sub_ne_zero.mpr (fun e => h (hr e))
  have n01 := hn (show (0:Fin 3)≠1 by decide)
  have n02 := hn (show (0:Fin 3)≠2 by decide)
  have n10 := hn (show (1:Fin 3)≠0 by decide)
  have n12 := hn (show (1:Fin 3)≠2 by decide)
  have n20 := hn (show (2:Fin 3)≠0 by decide)
  have n21 := hn (show (2:Fin 3)≠1 by decide)
  unfold rearEval quadValue
  field_simp [n01,n02,n10,n12,n20,n21]; ring

set_option maxHeartbeats 2400000 in
/-- Complete anchored join given the paid four-site moments, the three
literal front and rear seed reads, and the weighted fourth read. The
residue replay supplying hα and gate is separate. -/
theorem no_anchored_distinct_quadratic
    (p r w k g ell V : Fin 3 → K) (hr : Function.Injective r)
    (x y c wc gc ec m vc B d t η σ : K) (ht : t≠0) (hσ : σ≠0)
    (h1x : 1≠x) (h1y : 1≠y) (hxy : x≠y)
    (hx : anchorPoly x+t=0) (hy : anchorPoly y+t=0)
    (h0 : quadValue p 1=t*(B+η))
    (hpx : quadValue p x=t*(B+d*(x-1)+t*η))
    (hpy : quadValue p y=t*(B+d*(y-1)+t*η))
    (hG : wc*gc + ∑ i : Fin 3,w i*g i=0)
    (hK : (∑ i : Fin 3,(r i-c)*(w i*k i))=0)
    (haff : ∀ i,ell i=ec+m*(r i-c))
    (hδ : ∀ i,g i+ell i*k i=0)
    (hRear : ∀ i,quadValue p (r i)=σ*
      (k i*rearOffset r c 1 w i+t*slopeSamples k V η i))
    (hfour : ec*quadValue p c+σ*gc*(centerOffset r c 1 wc+t*(vc+η))=0)
    (hα : seamAlpha r k c ec gc≠0)
    (gate : let q := -(seamBeta r k V c ec gc vc)/seamAlpha r k c ec gc
      sampleDet (fun i => k i*rearOffset r c 1 w i) (slopeSamples k V q)
        (fun i => frontSlope B d q (r i))≠0) :
    False := by
  let U : Fin 3 → K := fun i => k i*rearOffset r c 1 w i
  have readEq : (fun i => quadValue p (r i))=
      (fun i => σ*(U i+t*slopeSamples k V η i)) := funext hRear
  have row := rearEval_quadratic p r hr c
  have hScale : rearEval r c (fun i => σ*(U i+t*slopeSamples k V η i)) =
      σ*rearEval r c (fun i => U i+t*slopeSamples k V η i) := by
    unfold rearEval
    ring
  rw [readEq,hScale] at row
  rw [← row] at hfour
  have f : ec*rearEval r c (fun i => U i+t*slopeSamples k V η i)+
      gc*(centerOffset r c 1 wc+t*(vc+η))=0 := by
    apply (mul_eq_zero.mp (_ : σ*_=0)).resolve_left hσ
    linear_combination hfour
  apply no_anchored_distinct_samples r k U V c ec gc (centerOffset r c 1 wc) vc B d t η σ
    ht (anchored_constant_seam r hr w k g ell c 1 wc gc ec m hG hK haff hδ) f _ hα gate
  intro i
  rw [← literal_front_anchor p x y t η B d h1x h1y hxy hx hy h0 hpx hpy]
  exact hRear i

#print axioms anchored_constant_seam
#print axioms literal_front_anchor
#print axioms no_anchored_distinct_quadratic

end RKResearch.Certified.SDIRKSeven.Anchored
end
