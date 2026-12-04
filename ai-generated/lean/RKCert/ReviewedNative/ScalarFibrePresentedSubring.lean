module

public import RKCert.ReviewedNative.ScalarFibreCircuit
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Ring.Prod

@[expose] public section

/-! A compatible characteristic-zero value and one value in the whole
reduced diagonal algebra form a subring of their product. In particular
sums and determinants of compatible inputs remain compatible, without
requiring the reduced algebra to be a field or even an integral domain. -/
namespace RKResearch.Certified.Graded.ScalarFibreReduction.Paired

variable {A K Q : Type*} [CommRing A] [CommRing K] [CommRing Q]
variable (f : A→+*K) (q : A→+*Q)

def common : Subring (K×Q) where
  carrier := { t | Presented f q t.1 t.2 }
  one_mem' :=by change Presented f q (1:K) (1:Q);simpa only [map_one] using Presented.of_source f q (1:A)
  zero_mem' :=by change Presented f q (0:K) (0:Q);simpa only [map_zero] using Presented.of_source f q (0:A)
  add_mem' :=fun u v=>u.add v
  mul_mem' :=fun u v=>u.mul v
  neg_mem' :=fun u=>u.neg

def left : common f q→+*K:=(RingHom.fst K Q).comp (common f q).subtype
def right : common f q→+*Q:=(RingHom.snd K Q).comp (common f q).subtype

theorem integer (n : ℤ) : Presented f q (n:K) (n:Q):=by
  simpa only [map_intCast] using Presented.of_source f q (n:A)

variable {f q}

theorem sub {x y : K} {z w : Q} (u : Presented f q x z) (v : Presented f q y w) :
    Presented f q (x-y) (z-w):=by simpa only [sub_eq_add_neg] using u.add v.neg

theorem sum {I : Type*} [Fintype I] (x : I→K) (z : I→Q) (h : ∀i,Presented f q (x i) (z i)) :
    Presented f q (∑i,x i) (∑i,z i):=by
  let v (i : I) : common f q:=⟨(x i,z i),h i⟩
  have H:=(∑i,v i).property
  change Presented f q (left f q (∑i,v i)) (right f q (∑i,v i)) at H
  rw [map_sum,map_sum] at H
  exact H

theorem det {I : Type*} [Fintype I] [DecidableEq I] (M : Matrix I I K) (N : Matrix I I Q)
    (h : ∀i j,Presented f q (M i j) (N i j)) : Presented f q M.det N.det:=by
  let B : Matrix I I (common f q):=Matrix.of (fun i j=>⟨(M i j,N i j),h i j⟩)
  have H:=B.det.property
  change Presented f q (left f q B.det) (right f q B.det) at H
  rw [RingHom.map_det,RingHom.map_det] at H
  exact H

end RKResearch.Certified.Graded.ScalarFibreReduction.Paired
