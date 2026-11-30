module

/-! Scalar actual second-ghost diagonal gates in the normalized K3 chart. -/@[expose] public section
namespace RKResearch.DIRK11WeightedFirstK3SecondDiagonal
open Lean.Grind
variable {R : Type} [CommRing R]

/-- The known b tap and the actual marked pair express the second
ghost diagonal via the small degree-two word, with all factors cleared. -/
theorem second_diagonal_factor
    (s r ell mu B1 Br Bs Cs K kappa lam t dg : R)
    (hb1 : B1=ell-mu) (hbr : Br=ell*r-mu) (hbs : Bs=ell*s-mu)
    (ht : r-1=t*Br)
    (hk : B1*kappa=lam) (hK : lam*K=Bs^2-(1+ell)*Cs)
    (hd : (s-r)*dg=(s-r)*Bs-Cs+(r-1)*kappa*K) :
    B1*(s-r)*dg=Br*((s-1)*Bs-(1+t)*Cs) := by
  have h1 : B1*(s-r)+(r-1)*Bs=Br*(s-1) := by
    rw [hb1,hbs,hbr]
    clear hb1 hbr hbs ht hk hK hd
    grind
  have h2 : B1+(r-1)*(1+ell)=(1+t)*Br := by
    calc
      _ = (ell*r-mu)+(r-1) := by
        rw [hb1]
        clear hb1 hbr hbs ht hk hK hd h1
        grind
      _ = Br+t*Br := by rw [← hbr,ht]
      _ = _ := by clear hb1 hbr hbs ht hk hK hd h1; grind
  calc
    _ = B1*((s-r)*dg) := by clear hb1 hbr hbs ht hk hK hd h1 h2; grind
    _ = B1*((s-r)*Bs-Cs)+(r-1)*(B1*kappa)*K := by
          rw [hd]
          clear hb1 hbr hbs ht hk hK hd h1 h2
          grind
    _ = (B1*(s-r)+(r-1)*Bs)*Bs-(B1+(r-1)*(1+ell))*Cs := by
          rw [hk]
          have h : (r-1)*lam*K=(r-1)*(lam*K) := by
            clear hb1 hbr hbs ht hk hK hd h1 h2
            grind
          rw [h,hK]
          clear hb1 hbr hbs ht hk hK hd h1 h2 h
          grind
    _ = _ := by rw [h1,h2]; clear hb1 hbr hbs ht hk hK hd h1 h2; grind

/-- Kill the auxiliary column by the actual first-row calibration,
then read the squared second diagonal. No inference from a square
to its base is made over a possibly nonreduced ring. -/
theorem square_read_at_second
    (r s Ar As e dr ir : R)
    (hAr : ir*Ar=1) (he : e*Ar=0)
    (hs : (s-r)*dr^2=e*As) :
    (s-r)*dr^2=0 := by
  have ez : e=0 := by
    calc
      _ = (ir*Ar)*e := by rw [hAr]; clear hAr he hs; grind
      _ = ir*(e*Ar) := by clear hAr he hs; grind
      _ = 0 := by rw [he]; clear hAr he hs; grind
  rw [hs,ez]
  clear hAr he hs ez
  grind

/-- The known first root yields a literal linear second-clock
formula whenever the genuine quadratic has another distinct root. -/
theorem deflated_quadratic
    (r s a0 a1 a2 : R) (hr : a0+a1*r+a2*r^2=0) :
    a0+a1*s+a2*s^2=(s-r)*(a1+a2*(s+r)) := by
  have h : a0=-(a1*r+a2*r^2) := by grind
  rw [h]
  clear hr h
  grind

end RKResearch.DIRK11WeightedFirstK3SecondDiagonal
#print axioms RKResearch.DIRK11WeightedFirstK3SecondDiagonal.second_diagonal_factor
#print axioms RKResearch.DIRK11WeightedFirstK3SecondDiagonal.square_read_at_second
#print axioms RKResearch.DIRK11WeightedFirstK3SecondDiagonal.deflated_quadratic
