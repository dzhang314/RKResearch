module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveMiddleWordPush
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Convert a left or right marked middle-clock read into
three literal exterior terms. This is linear algebra over the
coefficient ring; no determinant values are calculated. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.ArchiveQ0.ExteriorPencil.ReducedDeck
open SmallProjectiveCubicCut GradedPathHeight.MiddlePencil IntegralWord
open ArchiveQ0.FrontSlot ArchiveQ0.ExteriorPencil.NormalizedColumns

variable {R : Type*} [CommRing R]

private theorem pair_push_read (m p : Kernels R) (a b : Vectors R) :
    exteriorValue m p (view a b)=
      ExteriorPencil.contract (fun i j=>wedge (push m a) (push m b) i j*p i j) := by
  unfold exteriorValue
  apply congrArg (ExteriorPencil.contract : Kernels R→R)
  funext i j
  simp only [push,dotFour,pairPush,ExteriorPencil.contract,wedge,view]
  ring

private theorem push_add_word (m t : Kernels R) (a : Vectors R) (i : Fin 4) :
    push (addKernel m t) a i=push m a i+push t a i := by
  simp only [push,addKernel,dotFour]
  ring

private theorem polar_push_read (m t p : Kernels R) (a b : Vectors R) :
    exteriorPolar m t p (view a b)=ExteriorPencil.contract (fun i j=>
      (wedge (push m a) (push t b) i j+wedge (push t a) (push m b) i j)*p i j) := by
  simp only [exteriorPolar,pair_push_read,push_add_word,ExteriorPencil.contract,wedge]
  ring

private theorem contract_swap (q : Fin 4→Fin 4→Fin 4→Fin 4→R) :
    ExteriorPencil.contract (fun i j=>ExteriorPencil.contract (q i j))=
      ExteriorPencil.contract (fun k l=>ExteriorPencil.contract (fun i j=>q i j k l)) := by
  unfold ExteriorPencil.contract
  ring

private theorem mul_contract (a : R) (q : Kernels R) :
    a*ExteriorPencil.contract q=ExteriorPencil.contract (fun i j=>a*q i j) := by
  unfold ExteriorPencil.contract
  ring

private theorem transpose_exterior (m p q : Kernels R) :
    exteriorValue (fun i j=>m j i) q p=exteriorValue m p q := by
  simp only [exteriorValue,pairPush,mul_contract]
  rw [contract_swap]
  apply congrArg (ExteriorPencil.contract : Kernels R→R)
  funext i j
  apply congrArg (ExteriorPencil.contract : Kernels R→R)
  funext k l
  simp only [wedge]
  ring

private theorem symmetric_exterior {m : Kernels R} (s : ∀i j,m i j=m j i) (p q : Kernels R) :
    exteriorValue m q p=exteriorValue m p q := by
  have hs : (fun i j=>m j i)=m := funext fun i=>funext fun j=>s j i
  have e:=transpose_exterior m p q
  rwa [hs] at e

private theorem symmetric_polar {m t : Kernels R} (sm : ∀i j,m i j=m j i)
    (st : ∀i j,t i j=t j i) (p q : Kernels R) :
    exteriorPolar m t q p=exteriorPolar m t p q := by
  have ha (i j : Fin 4) : addKernel m t i j=addKernel m t j i :=
    congrArg₂ (fun x y : R=>x+y) (sm i j) (st i j)
  simp only [exteriorPolar,symmetric_exterior ha p q,symmetric_exterior sm p q,
    symmetric_exterior st p q]

private theorem held_polar_term (g x : R) (k : Kernels R) :
    exteriorPolar (wordBasis g []) (wordBasis g [none]) k (W g x)=
      ExteriorPencil.contract (fun i j=>wedge (push (wordBasis g [none]) (rearHop g x))
        (push (wordBasis g []) (rearHead g x)) i j*k i j) := by
  change exteriorPolar (wordBasis g []) (wordBasis g [none]) k
    (view (rearHop g x) (rearHead g x))=_
  rw [polar_push_read,empty_push_rear_hop]
  simp [wedge,mul_comm]

theorem front_empty_cross_read (g x : R) (k : Kernels R) :
    leftCross (wordBasis g [none]) (wordBasis g []) (rearHop g x) k=
      exteriorValue (wordBasis g [none]) (W g x) k := by
  unfold leftCross
  rw [left_push_eq_of_symm _ _ (hop_word_symmetric g),
    left_push_eq_of_symm _ _ (empty_word_symmetric g),empty_push_rear_hop,←pair_push_read]
  exact symmetric_exterior (hop_word_symmetric g) (W g x) k

theorem rear_empty_cross_read (g x : R) (k : Kernels R) :
    rightCross (wordBasis g [none]) (wordBasis g []) (rearHop g x) k=
      exteriorValue (wordBasis g [none]) k (W g x) := by
  unfold rightCross
  rw [empty_push_rear_hop]
  exact (pair_push_read _ _ _ _).symm

theorem front_mark_cross_read (g x : R) (k : Kernels R) :
    leftCross (wordBasis g [none]) (wordBasis g [some 0]) (rearHop g x) k=
      exteriorValue (wordBasis g [none]) (view (rearHop g x) (rearClock g x)) k+
      2*g*exteriorValue (wordBasis g [none]) (W g x) k+
      g^2*exteriorPolar (wordBasis g []) (wordBasis g [none]) (W g x) k := by
  let m:=wordBasis g []
  let t:=wordBasis g [none]
  let A:=push t (rearHop g x)
  let B:=push t (rearHead g x)
  let H:=push m (rearHead g x)
  let D:=push t (rearClock g x)
  have aux (i j : Fin 4) :
      wedge (leftPush t (rearHop g x)) (leftPush (wordBasis g [some 0]) (rearHop g x)) i j=
        wedge A D i j+2*g*wedge A B i j+g^2*wedge A H i j := by
    have h : leftPush t (rearHop g x)=A :=
      left_push_eq_of_symm _ _ (hop_word_symmetric g)
    simp only [h,left_mark_push_rear_hop,wedge,D,A,B,H,m,t]
    ring
  calc
    _=ExteriorPencil.contract (fun i j=>wedge A D i j*k i j)+
        2*g*ExteriorPencil.contract (fun i j=>wedge A B i j*k i j)+
        g^2*ExteriorPencil.contract (fun i j=>wedge A H i j*k i j) := by
      have hc :
          (fun i j=>wedge (leftPush (wordBasis g [none]) (rearHop g x))
            (leftPush (wordBasis g [some 0]) (rearHop g x)) i j*k i j)=
          (fun i j=>(wedge A D i j+2*g*wedge A B i j+g^2*wedge A H i j)*k i j) := by
        funext i j
        exact congrArg (fun z : R=>z*k i j) (aux i j)
      unfold leftCross
      rw [hc]
      unfold ExteriorPencil.contract
      ring
    _=_ := by
      dsimp only [A,B,H,D,m,t]
      have hw : view (rearHop g x) (rearHead g x)=W g x := rfl
      rw [←pair_push_read,←pair_push_read,←held_polar_term,hw,
        symmetric_exterior (hop_word_symmetric g) (view (rearHop g x) (rearClock g x)) k,
        symmetric_exterior (hop_word_symmetric g) (W g x) k,
        symmetric_polar (empty_word_symmetric g) (hop_word_symmetric g) (W g x) k]

theorem rear_mark_cross_read (g x : R) (k : Kernels R) :
    rightCross (wordBasis g [none]) (wordBasis g [some 0]) (rearHop g x) k=
      (1-2*g)*exteriorValue (wordBasis g [none]) k (W g x)-
      g^2*exteriorPolar (wordBasis g []) (wordBasis g [none]) k (W g x)-
      exteriorValue (wordBasis g [none]) k (view (rearHop g x) (rearClock g x)) := by
  let m:=wordBasis g []
  let t:=wordBasis g [none]
  let A:=push t (rearHop g x)
  let B:=push t (rearHead g x)
  let H:=push m (rearHead g x)
  let D:=push t (rearClock g x)
  have aux (i j : Fin 4) :
      wedge (push t (rearHop g x)) (push (wordBasis g [some 0]) (rearHop g x)) i j=
        (1-2*g)*wedge A B i j-g^2*wedge A H i j-wedge A D i j := by
    simp only [right_mark_push_rear_hop,wedge,D,A,B,H,m,t]
    ring
  calc
    _=(1-2*g)*ExteriorPencil.contract (fun i j=>wedge A B i j*k i j)-
        g^2*ExteriorPencil.contract (fun i j=>wedge A H i j*k i j)-
        ExteriorPencil.contract (fun i j=>wedge A D i j*k i j) := by
      have hc :
          (fun i j=>wedge (push (wordBasis g [none]) (rearHop g x))
            (push (wordBasis g [some 0]) (rearHop g x)) i j*k i j)=
          (fun i j=>((1-2*g)*wedge A B i j-g^2*wedge A H i j-wedge A D i j)*k i j) := by
        funext i j
        exact congrArg (fun z : R=>z*k i j) (aux i j)
      unfold rightCross
      rw [hc]
      unfold ExteriorPencil.contract
      ring
    _=_ := by
      dsimp only [A,B,H,D,m,t]
      have hw : view (rearHop g x) (rearHead g x)=W g x := rfl
      rw [←pair_push_read,←held_polar_term,←pair_push_read,hw]

/-- Reinsert the literal cut into the already verified shifted
exterior identity. This is not a division by the rear guard. -/
theorem hop_clock_view_split (g x : R) :
    view (rearHop g x) (rearClock g x)=
      addKernel (scaleKernel (cut g x) (W g x)) (scaleKernel (g*rearGuard x) (J g x)) := by
  funext i j
  have h:=congrFun (congrFun (shifted_exterior g x (0:R)) i) j
  simp only [add_zero,subKernel,scaleKernel,zero_mul,sub_zero,shiftedForms,view,wedge] at h
  simp only [view,wedge,addKernel,scaleKernel,W]
  linear_combination h

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.ArchiveQ0.ExteriorPencil.ReducedDeck
