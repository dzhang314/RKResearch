module
public import SDIRKSevenMonicFactorIdeals

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open Polynomial
open RKResearch.FiniteFreeResidueLift
open MonicQuotient (Q root mk redTo)

noncomputable section

abbrev AAFactorE (a : Spectral101Entry) := Q (res101Modulus a)
abbrev aaFactorS (a : Spectral101Entry) : AAFactorE a := root (res101Modulus a)
abbrev aaFactorActualZ (a : Spectral101Entry) : AAFactorE a := res101ReadVal a (res101Z a)
abbrev aaFactorF (a : Spectral101Entry) : Fin 31→AAFactorE a := aaFColumn (aaFactorS a)
abbrev aaFactorZPoly (a : Spectral101Entry) (fInv : AAFactorE a) := finiteMonic (aaFactorF a) fInv
abbrev AAFactorZ (a : Spectral101Entry) (fInv : AAFactorE a) := Q (aaFactorZPoly a fInv)
abbrev aaFactorZS {a : Spectral101Entry} (fInv : AAFactorE a) : AAFactorZ a fInv :=
  algebraMap (AAFactorE a) (AAFactorZ a fInv) (aaFactorS a)
abbrev aaFactorZZ {a : Spectral101Entry} (fInv : AAFactorE a) : AAFactorZ a fInv :=
  root (aaFactorZPoly a fInv)

abbrev aaFactorQ {a : Spectral101Entry} (fInv : AAFactorE a) : Fin 4→AAFactorZ a fInv :=
  aaQColumn (aaFactorZZ fInv) (aaFactorZS fInv)
abbrev aaFactorWPoly {a : Spectral101Entry} {fInv : AAFactorE a} (qInv : AAFactorZ a fInv) :=
  finiteMonic (aaFactorQ fInv) qInv
abbrev AAFactorW {a : Spectral101Entry} {fInv : AAFactorE a} (qInv : AAFactorZ a fInv) :=
  Q (aaFactorWPoly qInv)
abbrev aaFactorWS {a : Spectral101Entry} {fInv : AAFactorE a} (qInv : AAFactorZ a fInv) :
    AAFactorW qInv :=
  algebraMap (AAFactorZ a fInv) (AAFactorW qInv) (aaFactorZS fInv)
abbrev aaFactorWZ {a : Spectral101Entry} {fInv : AAFactorE a} (qInv : AAFactorZ a fInv) :
    AAFactorW qInv :=
  algebraMap (AAFactorZ a fInv) (AAFactorW qInv) (aaFactorZZ fInv)
abbrev aaFactorWW {a : Spectral101Entry} {fInv : AAFactorE a} (qInv : AAFactorZ a fInv) :
    AAFactorW qInv := root (aaFactorWPoly qInv)

abbrev aaFactorZSpecialize {a : Spectral101Entry} {fInv : AAFactorE a}
    (fZero : (aaFactorZPoly a fInv).eval (aaFactorActualZ a)=0) : AAFactorZ a fInv→+*AAFactorE a :=
  MonicQuotient.atRoot (aaFactorZPoly a fInv) (aaFactorActualZ a) fZero

abbrev aaSpecializedCubic {a : Spectral101Entry} {fInv : AAFactorE a}
    (fZero : (aaFactorZPoly a fInv).eval (aaFactorActualZ a)=0)
    (qInv : AAFactorZ a fInv) : (AAFactorE a)[X] :=
  finiteMonic (aaQColumn (aaFactorActualZ a) (aaFactorS a)) (aaFactorZSpecialize fZero qInv)

/-- Four concrete local polynomial receipts. The H cofactor is in the
full F quotient, and the K inverse is in the full specialized cubic.
Neither the common root nor the cubic can be substituted with only a
prime-field evaluation. -/
structure AAComponentZWReceipts (a : Spectral101Entry) where
  fInv : AAFactorE a
  fLeader : fInv*aaFactorF a (Fin.last 30)=1
  fZero : (aaFactorZPoly a fInv).eval (aaFactorActualZ a)=0
  qInv : AAFactorZ a fInv
  qLeader : qInv*aaFactorQ fInv (Fin.last 3)=1
  hCofactor : AAFactorZ a fInv
  hBezout : hCofactor*aaProjectionH (aaFactorZZ fInv) (aaFactorZS fInv)=
    aaFactorZZ fInv-algebraMap (AAFactorE a) (AAFactorZ a fInv) (aaFactorActualZ a)
  kInv : Q (aaSpecializedCubic fZero qInv)
  kUnit : (let M := Q (aaSpecializedCubic fZero qInv)
    aaCubicNormUnit (algebraMap (AAFactorE a) M (aaFactorActualZ a))
      (algebraMap (AAFactorE a) M (aaFactorS a)) (root (aaSpecializedCubic fZero qInv)))*kInv=1

theorem aaProjectionH_map {R T : Type*} [CommRing R] [CommRing T] (f : R→+*T) (z s : R) :
    f (aaProjectionH z s)=aaProjectionH (f z) (f s) := aaJointSelectors_map f z s 0 0

theorem aaHColumnEval {R : Type*} [CommRing R] (s z : R) :
    (finitePolynomial (fun j : Fin 93=>(secondaryInZ j).eval₂ (Int.castRingHom R) s)).eval z=
      aaProjectionH z s := by
  rw [←eval₂_id,finitePolynomial_eval₂]
  exact secondaryInZ_read s z

theorem aaHColumn_root {a : Spectral101Entry} {inv : AAFactorE a} :
    mk (aaFactorZPoly a inv)
      (finitePolynomial (fun j : Fin 93=>(secondaryInZ j).eval₂ (Int.castRingHom (AAFactorE a)) (aaFactorS a)))=
      aaProjectionH (aaFactorZZ inv) (aaFactorZS inv) := by
  rw [←MonicQuotient.eval₂_root,finitePolynomial_eval₂,
    ←aaHColumnEval (aaFactorZS inv) (aaFactorZZ inv),←eval₂_id,finitePolynomial_eval₂]
  have e (j : Fin 93) :
      algebraMap (AAFactorE a) (AAFactorZ a inv)
        ((secondaryInZ j).eval₂ (Int.castRingHom (AAFactorE a)) (aaFactorS a))=
      (secondaryInZ j).eval₂ (Int.castRingHom (AAFactorZ a inv)) (aaFactorZS inv) := by
    rw [hom_eval₂]
    congr 1
  simp only [e,RingHom.id_apply]

theorem aaFactorZSpecialize_alg {a : Spectral101Entry} {inv : AAFactorE a}
    (zero : (aaFactorZPoly a inv).eval (aaFactorActualZ a)=0) (x : AAFactorE a) :
    aaFactorZSpecialize zero (algebraMap (AAFactorE a) (AAFactorZ a inv) x)=x :=
  MonicQuotient.ev_algebraMap _ _ _ _ _

theorem aaFactorZSpecialize_root {a : Spectral101Entry} {inv : AAFactorE a}
    (zero : (aaFactorZPoly a inv).eval (aaFactorActualZ a)=0) :
    aaFactorZSpecialize zero (aaFactorZZ inv)=aaFactorActualZ a :=
  MonicQuotient.ev_root _ _ _ _

theorem finiteMonic_map {R T : Type*} [CommRing R] [CommRing T] {n : ℕ}
    (f : R→+*T) (b : Fin (n+1)→R) (i : R) :
    (finiteMonic b i).map f=finiteMonic (fun j=>f (b j)) (f i) := by
  rw [finiteMonic,finiteMonic,finitePolynomial_map]
  simp only [map_mul]

theorem aaFactorWPoly_specialize {a : Spectral101Entry} (c : AAComponentZWReceipts a) :
    (aaFactorWPoly c.qInv).map (aaFactorZSpecialize c.fZero)=aaSpecializedCubic c.fZero c.qInv := by
  rw [show aaFactorWPoly c.qInv=finiteMonic (aaFactorQ c.fInv) c.qInv from rfl,finiteMonic_map]
  congr 1
  funext i
  rw [show aaFactorQ c.fInv i=aaQColumn (aaFactorZZ c.fInv) (aaFactorZS c.fInv) i from rfl,
    aaQColumn_map,aaFactorZSpecialize_root,aaFactorZSpecialize_alg]

/-- Induce the stipulated two-generator unit ideal in the whole local
width-30 then width-3 algebra. The specialization kernel is paid by H,
so there is no unstated uniqueness at the selected horizon root. -/
theorem aaComponentZW_span_top {a : Spectral101Entry} (c : AAComponentZWReceipts a) :
    Ideal.span (Set.range (aaCubicNormGenerators (aaFactorWZ c.qInv) (aaFactorWS c.qInv)
      (aaFactorWW c.qInv)))=⊤ := by
  let F := aaFactorZPoly a c.fInv
  let W := aaFactorWPoly c.qInv
  let W₀ := aaSpecializedCubic c.fZero c.qInv
  let e := aaFactorZSpecialize c.fZero
  let r := redTo W e W₀ (aaFactorWPoly_specialize c)
  let H := aaProjectionH (aaFactorZZ c.fInv) (aaFactorZS c.fInv)
  let h := aaProjectionH (aaFactorWZ c.qInv) (aaFactorWS c.qInv)
  let k := aaCubicNormUnit (aaFactorWZ c.qInv) (aaFactorWS c.qInv) (aaFactorWW c.qInv)
  have wM : W.Monic := finiteMonic_monic _ _ c.qLeader
  have hm : h=algebraMap (AAFactorZ a c.fInv) (AAFactorW c.qInv) H := by
    exact (aaProjectionH_map (algebraMap _ _) _ _).symm
  have bz : RingHom.ker e≤Ideal.span ({H}:Set (AAFactorZ a c.fInv)) := by
    let p := finitePolynomial (fun j : Fin 93=>(secondaryInZ j).eval₂
      (Int.castRingHom (AAFactorE a)) (aaFactorS a))
    have pe : mk F p=H := aaHColumn_root
    rw [←pe]
    apply MonicQuotient.atRoot_ker_le_of_bezout F p (aaFactorActualZ a) c.fZero c.hCofactor
    rw [pe]
    exact c.hBezout
  have rk : IsUnit (r k) := by
    apply isUnit_iff_exists_inv.mpr
    refine ⟨c.kInv,?_⟩
    unfold k
    rw [aaCubicNormUnit_map]
    have rwz : r (aaFactorWZ c.qInv)=algebraMap (AAFactorE a) (Q W₀) (aaFactorActualZ a) := by
      rw [show aaFactorWZ c.qInv=algebraMap (AAFactorZ a c.fInv) (AAFactorW c.qInv)
        (aaFactorZZ c.fInv) from rfl]
      rw [show r=redTo W e W₀ (aaFactorWPoly_specialize c) from rfl,MonicQuotient.redTo_alg]
      exact congrArg (algebraMap (AAFactorE a) (Q W₀)) (aaFactorZSpecialize_root c.fZero)
    have rws : r (aaFactorWS c.qInv)=algebraMap (AAFactorE a) (Q W₀) (aaFactorS a) := by
      rw [show aaFactorWS c.qInv=algebraMap (AAFactorZ a c.fInv) (AAFactorW c.qInv)
        (aaFactorZS c.fInv) from rfl]
      rw [show r=redTo W e W₀ (aaFactorWPoly_specialize c) from rfl,MonicQuotient.redTo_alg]
      exact congrArg (algebraMap (AAFactorE a) (Q W₀)) (aaFactorZSpecialize_alg c.fZero (aaFactorS a))
    have rww : r (aaFactorWW c.qInv)=root W₀ := MonicQuotient.redTo_root _ _ _ _
    rw [rwz,rws,rww]
    exact c.kUnit
  have ksub : RingHom.ker r≤Ideal.span ({h}:Set (AAFactorW c.qInv)) := by
    rw [hm]
    exact MonicQuotient.redTo_ker wM e W₀ (aaFactorWPoly_specialize c) H bz
  have su := MonicQuotient.redTo_surj W e W₀ (aaFactorWPoly_specialize c)
    (MonicQuotient.atRoot_surjective F (aaFactorActualZ a) c.fZero)
  exact aaTwoGenerator_span_top_of_quotient_unit r su h k (fun x hx=>ksub hx) rk

#print axioms aaHColumn_root
#print axioms aaComponentZW_span_top

end
end RKResearch.Certified.MixedResidue.AAFour
end
