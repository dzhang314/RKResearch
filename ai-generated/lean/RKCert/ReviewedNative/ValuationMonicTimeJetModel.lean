module

public import RKCert.ReviewedNative.MonicCoefficientModel
import all RKCert.ReviewedNative.MonicCoefficientModel
import Mathlib.Algebra.Polynomial.Div

@[expose] public section

/-! A checked coefficient-vector model of the short power
quotient. A model equality is transported by a ring map; a
coefficient read is extracted only below the actual cutoff. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial MonicCoefficientModel

variable {A K S : Type*} [CommRing A] [CommRing K] [CommRing S]

def i38JetTail (A : Type*) [CommRing A] (n : ℕ) : Fin (n+1)→A :=
  fun _=>0

abbrev I38JetModel (A : Type*) [CommRing A] (n : ℕ) :=
  Model (n:=n) (i38JetTail A n)

theorem i38_jet_modulus (n : ℕ) :
    MonicCoefficientModel.modulus (i38JetTail A n)=(X:A[X])^(n+1) := by
  simp only [MonicCoefficientModel.modulus,coefficientPoly,i38JetTail,C_0,zero_mul,
    Finset.sum_const_zero,sub_zero]

noncomputable def i38JetPoly {n : ℕ} (f : A→+*K) (p : I38JetModel A n) : K[X] :=
  (coefficientPoly (MonicCoefficientModel.coeff p)).map f

theorem i38_jet_poly_coeff {n : ℕ} (f : A→+*K) (p : I38JetModel A n) (j : Fin (n+1)) :
    (i38JetPoly f p).coeff j.val=f (MonicCoefficientModel.coeff p j) := by
  rw [i38JetPoly,coeff_map,coefficientPoly_coeff]

noncomputable def i38JetLift [Nontrivial A] {n : ℕ} (f : A→+*S) (t : S)
    (nil : t^(n+1)=0) : I38JetModel A n→+*S :=
  MonicCoefficientModel.lift f t (by rw [i38_jet_modulus,eval₂_pow,eval₂_X,nil])

theorem i38_jet_lift_read [Nontrivial A] {n : ℕ} (f : A→+*S) (t : S)
    (nil : t^(n+1)=0) (p : I38JetModel A n) :
    i38JetLift (n:=n) f t nil p=(i38JetPoly f p).eval t := by
  rw [i38JetLift,MonicCoefficientModel.lift,RingHom.comp_apply]
  change AdjoinRoot.lift f t _ (MonicCoefficientModel.denote p)=_
  rw [denote_mk,AdjoinRoot.lift_mk,i38JetPoly,eval_map]

theorem i38_jet_lift_const [Nontrivial A] {n : ℕ} (f : A→+*S) (t : S)
    (nil : t^(n+1)=0) (a : A) :
    i38JetLift (n:=n) f t nil (constant a)=f a :=
  MonicCoefficientModel.lift_constant f t _ a

theorem i38_jet_lift_gen [Nontrivial A] {n : ℕ} (f : A→+*S) (t : S)
    (nil : t^(n+1)=0) :
    i38JetLift (n:=n) f t nil (generator (m:=i38JetTail A n))=t :=
  MonicCoefficientModel.lift_generator f t _

abbrev I38JetQuotient (K : Type*) [CommRing K] (n : ℕ) :=
  AdjoinRoot ((X:K[X])^(n+1))

noncomputable def i38JetMk (K : Type*) [CommRing K] (n : ℕ) : K[X]→+*I38JetQuotient K n :=
  AdjoinRoot.mk ((X:K[X])^(n+1))

theorem i38_jet_mk_nil (n : ℕ) :
    (i38JetMk K n (X:K[X]))^(n+1)=0 := by
  rw [←map_pow]
  exact AdjoinRoot.mk_self

noncomputable def i38JetMap [Nontrivial A] (f : A→+*K) (n : ℕ) :
    I38JetModel A n→+*I38JetQuotient K n :=
  i38JetLift (n:=n) ((i38JetMk K n).comp ((C : K→+*K[X]).comp f))
    (i38JetMk K n X) (i38_jet_mk_nil (K:=K) n)

theorem i38_jet_map_read [Nontrivial A] (f : A→+*K) (n : ℕ) (p : I38JetModel A n) :
    i38JetMap f n p=i38JetMk K n (i38JetPoly f p) := by
  let m:=i38JetMk K n
  let e:=eval₂RingHom (m.comp ((C : K→+*K[X]).comp f)) (m X)
  have hom : e=m.comp (mapRingHom f) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [e,coe_eval₂RingHom,eval₂_C,RingHom.comp_apply,coe_mapRingHom,map_C]
    · simp only [e,coe_eval₂RingHom,eval₂_X,RingHom.comp_apply,coe_mapRingHom,map_X]
  rw [i38JetMap,i38_jet_lift_read,i38JetPoly,eval_map]
  exact congrArg (fun h : A[X]→+*I38JetQuotient K n=>h (coefficientPoly (MonicCoefficientModel.coeff p))) hom

theorem i38_jet_mk_zero_iff {n : ℕ} (P : K[X]) :
    i38JetMk K n P=0 ↔ (X:K[X])^(n+1)∣P :=
  AdjoinRoot.mk_eq_zero

theorem i38_jet_mk_eq_iff {n : ℕ} (P Q : K[X]) :
    i38JetMk K n P=i38JetMk K n Q ↔ (X:K[X])^(n+1)∣P-Q :=
  AdjoinRoot.mk_eq_mk

theorem i38_jet_map_coeff [Nontrivial A] (f : A→+*K) (n : ℕ) (P : K[X])
    (p : I38JetModel A n) (eq : i38JetMk K n P=i38JetMap f n p) (j : Fin (n+1)) :
    P.coeff j.val=f (MonicCoefficientModel.coeff p j) := by
  rw [i38_jet_map_read] at eq
  have d:=(i38_jet_mk_eq_iff P (i38JetPoly f p)).mp eq
  have z:=X_pow_dvd_iff.mp d j.val j.isLt
  rw [coeff_sub,i38_jet_poly_coeff] at z
  exact sub_eq_zero.mp z

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
