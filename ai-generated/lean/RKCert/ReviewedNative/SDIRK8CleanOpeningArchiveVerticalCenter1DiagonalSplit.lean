module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1PackedBands
import RKCert.ReviewedNative.IntegerChunkedBezout
import Mathlib.Tactic.Ring

@[expose] public section

/-! Split every diagonal polynomial at a fixed width, keeping both
outer Horner variables and the starting weight unchanged. The
rightward shift is the fixed width even for short atoms, because
their dropped tails are zero. No finite candidate occurs here. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
open VerticalCenter2Cross (baseOpening)
open IntegerPolyRootReplay IntegerPolyRootReplay.QuadraticAffine IntegerPolyRootReplay.Packing

def mapDiagonalLists (f : ZP→ZP) (t : List (List ZP)) : List (List ZP) :=
  t.map (List.map f)

private theorem eval_take_drop_fixed {R : Type*} [CommRing R] (x : R) (d : ℕ) (p : ZP) :
    eval p x=eval (p.take d) x+x^d*eval (p.drop d) x := by
  have e:=Chunked.eval_append (p.take d) (p.drop d) x
  rw [List.take_append_drop] at e
  by_cases h : d≤p.length
  · simpa only [List.length_take,Nat.min_eq_left h] using e
  · have hd : p.drop d=[] := List.drop_eq_nil_of_le (Nat.le_of_lt (Nat.lt_of_not_ge h))
    simpa only [hd,eval,mul_zero,add_zero] using e

private theorem norm_take_drop (d : ℕ) (p : ZP) :
    Packing.norm p=Packing.norm (p.take d)+Packing.norm (p.drop d) := by
  have e : Packing.norm (p.take d++p.drop d)=
      Packing.norm (p.take d)+Packing.norm (p.drop d) := by
    simp only [Packing.norm,List.map_append,List.sum_append]
  simpa only [List.take_append_drop] using e

private theorem row_component_read_split {R : Type*} [CommRing R] (x : R)
    (projection : Base→ℤ) (a w : Base) (d : ℕ) (p : List ZP) :
    Packing.read x (rowComponent projection a w p)=
      Packing.read x (rowComponent projection a w (p.map (List.take d)))+
        x^d*Packing.read x (rowComponent projection a w (p.map (List.drop d))) := by
  induction p generalizing w with
  | nil=>
    simp only [List.map_nil,rowComponent,Packing.read,eval,mul_zero,add_zero]
  | cons t p ih=>
    simp only [List.map_cons,rowComponent,Packing.read,eval_take_drop_fixed x d t,ih (w*a)]
    ring

private theorem row_component_bound_split (projection : Base→ℤ) (a w : Base)
    (d : ℕ) (p : List ZP) :
    bound (rowComponent projection a w p)=
      bound (rowComponent projection a w (p.map (List.take d)))+
        bound (rowComponent projection a w (p.map (List.drop d))) := by
  induction p generalizing w with
  | nil=>
    simp only [List.map_nil,rowComponent,bound,Packing.norm,List.sum_nil,zero_add]
  | cons t p ih=>
    simp only [List.map_cons,rowComponent,bound,norm_take_drop d t,ih (w*a),Nat.mul_add]
    ac_rfl

theorem tensor_component_read_split {R : Type*} [CommRing R] (x : R)
    (projection : Base→ℤ) (a b w : Base) (d : ℕ) (t : List (List ZP)) :
    Packing.read x (tensorComponent projection a b w t)=
      Packing.read x (tensorComponent projection a b w (mapDiagonalLists (List.take d) t))+
        x^d*Packing.read x (tensorComponent projection a b w (mapDiagonalLists (List.drop d) t)) := by
  induction t generalizing w with
  | nil=>
    simp only [mapDiagonalLists,List.map_nil,tensorComponent,Packing.read,eval,mul_zero,add_zero]
  | cons p t ih=>
    simp only [mapDiagonalLists,List.map_cons,tensorComponent,Packing.read,
      row_component_read_split x projection a w d p,ih (w*b)]
    ring

theorem tensor_component_bound_split (projection : Base→ℤ) (a b w : Base)
    (d : ℕ) (t : List (List ZP)) :
    bound (tensorComponent projection a b w t)=
      bound (tensorComponent projection a b w (mapDiagonalLists (List.take d) t))+
        bound (tensorComponent projection a b w (mapDiagonalLists (List.drop d) t)) := by
  induction t generalizing w with
  | nil=>
    simp only [mapDiagonalLists,List.map_nil,tensorComponent,bound,Packing.norm,List.sum_nil,zero_add]
  | cons p t ih=>
    simp only [mapDiagonalLists,List.map_cons,tensorComponent,bound,
      row_component_bound_split projection a w d p,ih (w*b)]
    ac_rfl

theorem center_one_band_read_split {R : Type*} [CommRing R] (x : R) (projection : Base→ℤ)
    (k d : ℕ) (t : List (List ZP)) :
    Packing.read x (centerOneBand projection k t)=
      Packing.read x (centerOneBand projection k (mapDiagonalLists (List.take d) t))+
        x^d*Packing.read x (centerOneBand projection k (mapDiagonalLists (List.drop d) t)) :=
  tensor_component_read_split x projection (baseOpening+1) baseOpening
    ((7:Base)*baseOpening^k) d t

theorem center_one_band_bound_split (projection : Base→ℤ) (k d : ℕ)
    (t : List (List ZP)) :
    bound (centerOneBand projection k t)=
      bound (centerOneBand projection k (mapDiagonalLists (List.take d) t))+
        bound (centerOneBand projection k (mapDiagonalLists (List.drop d) t)) :=
  tensor_component_bound_split projection (baseOpening+1) baseOpening
    ((7:Base)*baseOpening^k) d t

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
