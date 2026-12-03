module

public import RKCert.ReviewedNative.FiveSiteCardinalSquare
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.FiveSiteCardinal
open scoped BigOperators
variable {R : Type*} [CommRing R]

def otherProduct (v : Fin 5→R) (i : Fin 5) := v (i+1)*v (i+2)*v (i+3)*v (i+4)
def contracted (u v : Fin 5→R) := ∑ i,(u i)^2*otherProduct v i

theorem cyclic_product (v : Fin 5→R) (i : Fin 5) :
    ∏ j ∈ Finset.univ.erase i,v j=otherProduct v i := by
  have set : ∀ i : Fin 5,Finset.univ.erase i={i+1,i+2,i+3,i+4}:=by decide
  have n1 : ∀ i : Fin 5,i+1 ∉ ({i+2,i+3,i+4}:Finset (Fin 5)):=by decide
  have n2 : ∀ i : Fin 5,i+2 ∉ ({i+3,i+4}:Finset (Fin 5)):=by decide
  have n3 : ∀ i : Fin 5,i+3 ∉ ({i+4}:Finset (Fin 5)):=by decide
  rw [set,Finset.prod_insert (n1 i),Finset.prod_insert (n2 i),Finset.prod_insert (n3 i),
    Finset.prod_singleton]
  unfold otherProduct
  ring

theorem square_contract (c : Fin 5→R) (M : ℕ→R) (p q : R) :
    squareRead c M p q=contracted (lineRead c (fun i=>readCorner c i M) p q)
      (fun i=>corner c i (c i)*readCorner c i M) := by
  simp only [squareRead,contracted,cyclic_product]

theorem contract_scale (u v q w : Fin 5→R) (a b : R) (uq : ∀ i,u i=a*q i)
    (vw : ∀ i,v i=b*w i) : contracted u v=a^2*b^4*contracted q w := by
  unfold contracted
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [otherProduct,uq,vw]
  ring

theorem square_scale (c : Fin 5→R) (M : ℕ→R) (p q t d e : R) :
    squareRead (fun i=>t*c i) (fun k=>e*t^k*M k) (d*p) (d*q)=
      (e*t^5*d)^2*(e*t^8)^4*squareRead c M p q := by
  rw [square_contract,square_contract]
  apply contract_scale
  · intro i
    have v (j) : readCorner (fun i=>t*c i) j (fun k=>e*t^k*M k)=e*t^4*readCorner c j M:=by
      unfold readCorner readFour
      ring
    simp only [lineRead,v]
    ring
  · intro i
    unfold readCorner readFour corner valueFour
    ring

theorem calibrated_square (c : Fin 5→R) (M : ℕ→R) (p q : R) (E V I W : Fin 5→R)
    (e v a b : R) (ce : ∀ i,corner c i (c i)=e*E i)
    (cv : ∀ i,readCorner c i M=v*V i)
    (ci : ∀ i,lineRead c V p q i=a*I i) (cw : ∀ i,E i*V i=b*W i) :
    squareRead c M p q=(v*a)^2*(e*v*b)^4*contracted I W := by
  rw [square_contract]
  apply contract_scale
  · intro i
    change lineRead c (fun j=>readCorner c j M) p q i=(v*a)*I i
    rw [mul_assoc,←ci]
    simp only [lineRead,cv]
    ring
  · intro i
    rw [ce,cv]
    calc
      e*E i*(v*V i)=(e*v)*(E i*V i) := by ring
      _=(e*v*b)*W i := by rw [cw];ring

end RKResearch.Certified.FiveSiteCardinal
