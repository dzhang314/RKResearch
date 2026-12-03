module

public import RKCert.ReviewedNative.FiveSiteCardinalRead
import Mathlib.Tactic.Ring

@[expose] public section
/-! A square obstruction read on five sites from the ordinary moments and
the first two individual defects only. No divisions are used. -/
namespace RKResearch.Certified.FiveSiteCardinal

open scoped BigOperators
variable {R : Type*} [CommRing R]

def lineRead (c : Fin 5 → R) (V : Fin 5 → R) (d0 d1 : R) (i : Fin 5) : R :=
  (c 1-c i)*V 0*d0 +(c i-c 0)*V 1*d1

def squareRead (c : Fin 5 → R) (M : ℕ → R) (d0 d1 : R) : R :=
  let V:=fun i=>readCorner c i M
  let W:=fun i=>corner c i (c i)*V i
  ∑ i,(lineRead c V d0 d1 i)^2*(∏ j ∈ Finset.univ.erase i,W j)

theorem square_zero (r c d : Fin 5 → R)
    (z0 : moment (fun i=>r i*d i) c 0=0) (z1 : moment (fun i=>r i*d i) c 1=0)
    (z2 : moment (fun i=>r i*d i) c 2=0) (sq : ∑ i,r i*(d i)^2=0) :
    squareRead c (moment r c) (d 0) (d 1)=0 := by
  let V:=fun i=>readCorner c i (moment r c)
  let W:=fun i=>corner c i (c i)*V i
  let v:=fun i=>r i*d i
  have card (i) : V i=r i*corner c i (c i):=read_corner_moments r c i
  have aff (i) : V i*d i=moment v c 4-total c*moment v c 3+c i*moment v c 3:=by
    rw [card,mul_right_comm]
    exact affine_corner v c z0 z1 z2 i
  have lin (i) : lineRead c V (d 0) (d 1) i=(c 1-c 0)*(V i*d i):=by
    unfold lineRead
    rw [mul_assoc,mul_assoc,aff,aff,aff]
    ring
  change (∑ i,(lineRead c V (d 0) (d 1) i)^2*(∏ j ∈ Finset.univ.erase i,W j))=0
  calc
    _ = ∑ i,((c 1-c 0)^2*(∏ j,W j))*(r i*(d i)^2) := by
      apply Finset.sum_congr rfl
      intro i _
      have allW:=Finset.mul_prod_erase Finset.univ W (Finset.mem_univ i)
      rw [←allW,lin]
      change _=(_^2*((corner c i (c i)*V i)*_))*(r i*(d i)^2)
      rw [card]
      ring
    _ = ((c 1-c 0)^2*(∏ j,W j))*(∑ i,r i*(d i)^2) := (Finset.mul_sum ..).symm
    _ = 0 := by rw [sq,mul_zero]

end RKResearch.Certified.FiveSiteCardinal
