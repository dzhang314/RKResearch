module

/-! Cleared actual second-marked identities in the normalized DIRK11 K3 chart. -/@[expose] public section
namespace RKResearch.DIRK11WeightedFirstK3Marked

open Lean.Grind
variable {R : Type} [CommRing R]

/-- Multiplying the paid second-marked row by the four-sample ratio
and the live (B(1)) produces the actual second primitive residual. -/
theorem second_marked_product
    (x r b1 B C Λ κ K pγ IP IIP M ν Hc IR lam : R)
    (hb : B*pγ=IP) (hc : C*pγ=IIP)
    (hL : Λ*pγ=M-ν*Hc) (hK : K*pγ=-IR)
    (hk : b1*κ=lam) :
    b1*(x^2*B-(x+r)*C+(r-1)*(x-1)*κ*K-Λ)*pγ =
      b1*(x^2*IP-(x+r)*IIP-M+ν*Hc) +(1-r)*(x-1)*lam*IR := by
  calc
    _ = b1*(x^2*(B*pγ)-(x+r)*(C*pγ)-(Λ*pγ))+
          (r-1)*(x-1)*(b1*κ)*(K*pγ) := by
            clear hb hc hL hK hk
            grind
    _ = _ := by rw [hb,hc,hL,hK,hk]; grind

/-- Cancellation of the (delta)-component and integration by parts
leave the same primitive shape which controls the genuine live affine
coefficient. No division is performed here. -/
theorem anchored_second_mark_shape
    (x r ell mu B1 Bx Br lam IP IIP IIIP IIR IR M δ ν Hc: R)
    (hB1 : B1=ell-mu) (hBx : Bx=ell*x-mu) (hBr : Br=ell*r-mu)
    (hM : M=x^2*IP-2*x*IIP+2*IIIP)
    (hR : lam*IIR=(1+2*ell)*IIIP-Bx*IIP)
    (hδ : δ=(1-x)*IR+IIR) :
    B1*(x^2*IP-(x+r)*IIP-M+ν*Hc)+(1-r)*(x-1)*lam*IR =
      Br*(x-1)*IIP-(2*Br+(r-1))*IIIP-(1-r)*lam*δ+B1*ν*Hc := by
  have hstep : (x-1)*lam*IR=lam*IIR-lam*δ := by
    rw [hδ]
    clear hB1 hBx hBr hM hR hδ
    grind
  calc
    _=B1*((x-r)*IIP-2*IIIP+ν*Hc)+(1-r)*((x-1)*lam*IR) := by
        rw [hM]
        clear hB1 hBx hBr hM hR hδ hstep
        grind
    _=_ := by
      rw [hstep,hR,hB1,hBx,hBr]
      clear hB1 hBx hBr hM hR hδ hstep
      grind

/-- If the new cofactor slope were zero on (X-r), its other actual
annihilators would force it to act by scalar evaluation at (r). -/
theorem cofactor_loss_evaluation
    (r s l0 l1 l2 l3 a0 a1 a2 a3 : R)
    (h1 : l1=r*l0)
    (h2 : l2=(r+s)*l1-r*s*l0)
    (h3 : l3=(r+s)*l2-r*s*l1) :
    l0*a0+l1*a1+l2*a2+l3*a3=l0*(a0+r*a1+r^2*a2+r^3*a3) := by
  rw [h3,h2,h1]
  clear h1 h2 h3
  grind

/-- The same physical second clock pays the affine and quadratic
conditions. The two conclusions are the cleared compact projection
words and retain zero formal pivots. -/
theorem compact_marked_projection
    (s u v e0 e1 q0 q1 q2 : R) (hs : u=v*s)
    (he : e0+e1*s=0) (hq : q0+q1*s+q2*s^2=0) :
    v*e0+u*e1=0 ∧ q0*v^2+q1*u*v+q2*u^2=0 := by
  constructor
  · calc
      _=v*(e0+e1*s) := by
        rw [hs]
        clear hs he hq
        grind
      _=0 := by rw [he]; grind
  · calc
      _=v^2*(q0+q1*s+q2*s^2) := by
        rw [hs]
        clear hs he hq
        grind
      _=0 := by rw [hq]; grind

private def intDet : Nat → List (List Int) → Int
  | 0, _ => 1
  | n+1, m =>
    ((List.range (n+1)).map (fun j =>
      (-1 : Int)^j * ((m.headD [])[j]?.getD 0) *
      intDet n (m.drop 1 |>.map (fun row => row.take j ++ row.drop (j+1))))).sum

/-- Standard-kernel arithmetic check of the independently computed
(5	imes5) old-clock Jacobian at the good place 107. -/
theorem jacobian_matrix_mod107 :
    intDet 5 [[29,45,0,0,0],[29,51,43,0,0],[3,81,10,87,0],
       [54,14,18,94,30],[34,21,70,24,101]] % 107 = 57 := by decide

end RKResearch.DIRK11WeightedFirstK3Marked

#print axioms RKResearch.DIRK11WeightedFirstK3Marked.second_marked_product
#print axioms RKResearch.DIRK11WeightedFirstK3Marked.anchored_second_mark_shape
#print axioms RKResearch.DIRK11WeightedFirstK3Marked.cofactor_loss_evaluation
#print axioms RKResearch.DIRK11WeightedFirstK3Marked.compact_marked_projection
#print axioms RKResearch.DIRK11WeightedFirstK3Marked.jacobian_matrix_mod107
