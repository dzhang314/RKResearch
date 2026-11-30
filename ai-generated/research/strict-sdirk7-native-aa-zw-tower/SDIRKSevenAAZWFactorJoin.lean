module
public import SDIRKSevenAAZWComponent

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open Polynomial
open RKResearch.FiniteFreeResidueLift
open MonicQuotient (redTo root mk)

noncomputable section

def AALocalZWReceipts : Type :=
  ∀ a : Spectral101Entry,a∈spectral101Entries→AAComponentZWReceipts a

theorem res101Modulus_dvd_product {a : Spectral101Entry} (l : List Spectral101Entry)
    (h : a∈l) : res101Modulus a∣res101Product l := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rcases List.mem_cons.mp h with rfl|hh
    · exact dvd_mul_right _ _
    · exact (ih hh).trans (dvd_mul_left _ _)

def aaSpectralFactor (a : Spectral101Entry) (h : a∈spectral101Entries) : AAResS→+*AAFactorE a :=
  MonicQuotient.toFactor spectral101Polynomial (res101Modulus a) (res101Modulus_dvd_product _ h)

def aaSpectralFactorElt (a : Spectral101Entry) : AAResS :=
  mk spectral101Polynomial (res101Modulus a)

theorem aaSpectralFactor_prod :
    (spectral101Entries.map aaSpectralFactorElt).prod=0 := by
  have lprod (l : List Spectral101Entry) :
      (l.map aaSpectralFactorElt).prod=mk spectral101Polynomial (res101Product l) := by
    induction l with
    | nil => simp [res101Product]
    | cons a l ih =>
      rw [List.map_cons,List.prod_cons,ih]
      change mk spectral101Polynomial (res101Modulus a)*mk spectral101Polynomial (res101Product l)=
        mk spectral101Polynomial (res101Modulus a*res101Product l)
      rw [map_mul]
  exact (lprod spectral101Entries).trans (MonicQuotient.mk_self spectral101Polynomial)

theorem aaSpectralFactor_root (a : Spectral101Entry) (h : a∈spectral101Entries) :
    aaSpectralFactor a h aaResSRoot=aaFactorS a := by
  change MonicQuotient.toFactor _ _ _ (mk spectral101Polynomial X)=mk (res101Modulus a) X
  exact MonicQuotient.toFactor_mk _ _ _ _

theorem aaSpectralFactor_F (a : Spectral101Entry) (h : a∈spectral101Entries) (i : Fin 31) :
    aaSpectralFactor a h (aaResFCoeffs i)=aaFactorF a i := by
  change aaSpectralFactor a h (aaFColumn aaResSRoot i)=aaFColumn (aaFactorS a) i
  rw [aaFColumn_map,aaSpectralFactor_root]

theorem inverse_from_same_lead {R : Type*} [CommRing R] {a b d : R}
    (x : a*d=1) (y : b*d=1) : a=b := by
  calc
    a=a*1 := (mul_one a).symm
    _=a*(b*d) := congrArg (a*·) y.symm
    _=b*(a*d) := mul_left_comm _ _ _
    _=b := by rw [x,mul_one]

theorem local_factor_ideal_of_unit {R T : Type*} [CommRing R] [CommRing T]
    (f : R→+*T) (su : Function.Surjective f) (g d : R)
    (ker : RingHom.ker f≤Ideal.span ({d}:Set R)) (u : IsUnit (f g)) :
    Ideal.span ({g}:Set R)⊔Ideal.span ({d}:Set R)=⊤ := by
  apply ideal_sup_factor_top_of_map f su _ d ker
  rw [Ideal.map_span, Set.image_singleton]
  exact Ideal.span_singleton_eq_top.mpr u

theorem aaGlobalFLeader_unit (data : AALocalZWReceipts) :
    IsUnit (aaResFCoeffs (Fin.last 30)) := by
  apply Ideal.span_singleton_eq_top.mp
  apply ideal_top_of_zero_product _ _ aaSpectralFactor_prod
  rintro _ hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  let c := data a ha
  apply local_factor_ideal_of_unit (aaSpectralFactor a ha)
    (MonicQuotient.toFactor_surj _ _ _) _ _ (MonicQuotient.toFactor_ker _ _ _)
  rw [aaSpectralFactor_F]
  exact isUnit_iff_exists_inv.mpr ⟨c.fInv, by rw [mul_comm,c.fLeader]⟩

section GlobalZ

variable (fInv : AAResS) (fLead : fInv*aaResFCoeffs (Fin.last 30)=1)
variable {a : Spectral101Entry} (ha : a∈spectral101Entries) (c : AAComponentZWReceipts a)

include fLead in
theorem aaFactor_Z_poly :
    (aaResZPoly fInv).map (aaSpectralFactor a ha)=aaFactorZPoly a c.fInv := by
  have fi : aaSpectralFactor a ha fInv=c.fInv := by
    apply inverse_from_same_lead _ c.fLeader
    rw [←aaSpectralFactor_F a ha,←map_mul,fLead,map_one]
  rw [show aaResZPoly fInv=finiteMonic aaResFCoeffs fInv from rfl,finiteMonic_map,fi]
  congr 1
  funext i
  exact aaSpectralFactor_F a ha i

def aaFactor_Z : AAResZ fInv→+*AAFactorZ a c.fInv :=
  redTo (aaResZPoly fInv) (aaSpectralFactor a ha) (aaFactorZPoly a c.fInv) (aaFactor_Z_poly fInv fLead ha c)

theorem aaFactor_Z_surj : Function.Surjective (aaFactor_Z fInv fLead ha c) :=
  MonicQuotient.redTo_surj _ _ _ _ (MonicQuotient.toFactor_surj _ _ _)

def aaZFactorElt (fInv : AAResS) (a : Spectral101Entry) : AAResZ fInv :=
  algebraMap AAResS (AAResZ fInv) (aaSpectralFactorElt a)

theorem aaFactor_Z_ker :
    RingHom.ker (aaFactor_Z fInv fLead ha c)≤Ideal.span ({aaZFactorElt fInv a}:Set (AAResZ fInv)) :=
  MonicQuotient.redTo_ker (finiteMonic_monic _ _ fLead) _ _ _ _
    (MonicQuotient.toFactor_ker _ _ _)

theorem aaFactor_Z_s :
    aaFactor_Z fInv fLead ha c (aaResZS fInv)=aaFactorZS c.fInv := by
  change redTo _ _ _ _ (algebraMap AAResS (AAResZ fInv) aaResSRoot)=_
  rw [MonicQuotient.redTo_alg,aaSpectralFactor_root]

theorem aaFactor_Z_z :
    aaFactor_Z fInv fLead ha c (aaResZRoot fInv)=aaFactorZZ c.fInv :=
  MonicQuotient.redTo_root _ _ _ _

theorem aaFactor_Z_q (i : Fin 4) :
    aaFactor_Z fInv fLead ha c (aaResQCoeffs fInv i)=aaFactorQ c.fInv i := by
  change aaFactor_Z fInv fLead ha c (aaQColumn (aaResZRoot fInv) (aaResZS fInv) i)=_
  rw [aaQColumn_map,aaFactor_Z_z,aaFactor_Z_s]

theorem aaZFactor_prod : (spectral101Entries.map (aaZFactorElt fInv)).prod=0 := by
  change (spectral101Entries.map (Function.comp (algebraMap AAResS (AAResZ fInv)) aaSpectralFactorElt)).prod=0
  rw [←List.map_map,←map_list_prod,aaSpectralFactor_prod,map_zero]

include fLead in
theorem aaGlobalQLeader_unit (data : AALocalZWReceipts) :
    IsUnit (aaResQCoeffs fInv (Fin.last 3)) := by
  apply Ideal.span_singleton_eq_top.mp
  apply ideal_top_of_zero_product _ _ (aaZFactor_prod fInv)
  rintro _ hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  let c := data a ha
  apply local_factor_ideal_of_unit (aaFactor_Z fInv fLead ha c) (aaFactor_Z_surj fInv fLead ha c)
    _ _ (aaFactor_Z_ker fInv fLead ha c)
  rw [aaFactor_Z_q]
  exact isUnit_iff_exists_inv.mpr ⟨c.qInv,by rw [mul_comm,c.qLeader]⟩

end GlobalZ

section GlobalW
variable {fInv : AAResS} (fLead : fInv*aaResFCoeffs (Fin.last 30)=1)
variable (qInv : AAResZ fInv) (qLead : qInv*aaResQCoeffs fInv (Fin.last 3)=1)
variable {a : Spectral101Entry} (ha : a∈spectral101Entries) (c : AAComponentZWReceipts a)

include qLead in
theorem aaFactor_W_poly :
    (aaResWPoly qInv).map (aaFactor_Z fInv fLead ha c)=aaFactorWPoly c.qInv := by
  have qi : aaFactor_Z fInv fLead ha c qInv=c.qInv := by
    apply inverse_from_same_lead _ c.qLeader
    rw [←aaFactor_Z_q fInv fLead ha c,←map_mul,qLead,map_one]
  rw [show aaResWPoly qInv=finiteMonic (aaResQCoeffs fInv) qInv from rfl,finiteMonic_map,qi]
  congr 1
  funext i
  exact aaFactor_Z_q fInv fLead ha c i

def aaFactor_W : AAResW qInv→+*AAFactorW c.qInv :=
  redTo (aaResWPoly qInv) (aaFactor_Z fInv fLead ha c) (aaFactorWPoly c.qInv)
    (aaFactor_W_poly fLead qInv qLead ha c)

theorem aaFactor_W_surj : Function.Surjective (aaFactor_W fLead qInv qLead ha c) :=
  MonicQuotient.redTo_surj _ _ _ _ (aaFactor_Z_surj fInv fLead ha c)

def aaWFactorElt (qInv : AAResZ fInv) (a : Spectral101Entry) : AAResW qInv :=
  algebraMap (AAResZ fInv) (AAResW qInv) (aaZFactorElt fInv a)

theorem aaFactor_W_ker :
    RingHom.ker (aaFactor_W fLead qInv qLead ha c)≤Ideal.span ({aaWFactorElt qInv a}:Set (AAResW qInv)) :=
  MonicQuotient.redTo_ker (finiteMonic_monic _ _ qLead) _ _ _ _ (aaFactor_Z_ker fInv fLead ha c)

theorem aaFactor_W_s :
    aaFactor_W fLead qInv qLead ha c (aaResWS qInv)=aaFactorWS c.qInv := by
  change redTo _ _ _ _ (algebraMap (AAResZ fInv) (AAResW qInv) (aaResZS fInv))=_
  rw [MonicQuotient.redTo_alg,aaFactor_Z_s]

theorem aaFactor_W_z :
    aaFactor_W fLead qInv qLead ha c (aaResWZ qInv)=aaFactorWZ c.qInv := by
  change redTo _ _ _ _ (algebraMap (AAResZ fInv) (AAResW qInv) (aaResZRoot fInv))=_
  rw [MonicQuotient.redTo_alg,aaFactor_Z_z]

theorem aaFactor_W_w :
    aaFactor_W fLead qInv qLead ha c (aaResWRoot qInv)=aaFactorWW c.qInv :=
  MonicQuotient.redTo_root _ _ _ _

theorem aaWFactor_prod : (spectral101Entries.map (aaWFactorElt qInv)).prod=0 := by
  change (spectral101Entries.map (Function.comp (algebraMap (AAResZ fInv) (AAResW qInv)) (aaZFactorElt fInv))).prod=0
  rw [←List.map_map,←map_list_prod,aaZFactor_prod fInv,map_zero]

include fLead qLead in
theorem aaGlobalZW_top (data : AALocalZWReceipts) :
    Ideal.span (Set.range (aaCubicNormGenerators (aaResWZ qInv) (aaResWS qInv) (aaResWRoot qInv)))=⊤ := by
  let g := aaCubicNormGenerators (aaResWZ qInv) (aaResWS qInv) (aaResWRoot qInv)
  change Ideal.span (Set.range g)=⊤
  apply ideal_top_of_zero_product _ _ (aaWFactor_prod qInv)
  rintro _ hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  let c := data a ha
  let r := aaFactor_W fLead qInv qLead ha c
  apply ideal_sup_factor_top_of_map r (aaFactor_W_surj fLead qInv qLead ha c)
    _ _ (aaFactor_W_ker fLead qInv qLead ha c)
  rw [Ideal.map_span,←Set.range_comp]
  have rhs : (r ∘ g)=aaCubicNormGenerators (aaFactorWZ c.qInv) (aaFactorWS c.qInv) (aaFactorWW c.qInv) := by
    funext i
    change r (aaCubicNormGenerators (aaResWZ qInv) (aaResWS qInv) (aaResWRoot qInv) i)=_
    rw [aaCubicNormGenerators_map]
    change aaCubicNormGenerators (aaFactor_W fLead qInv qLead ha c (aaResWZ qInv))
      (aaFactor_W fLead qInv qLead ha c (aaResWS qInv))
      (aaFactor_W fLead qInv qLead ha c (aaResWRoot qInv)) i=_
    rw [aaFactor_W_z,aaFactor_W_s,aaFactor_W_w]
  rw [rhs]
  exact aaComponentZW_span_top c

end GlobalW

/-- The complete structural arithmetic join. Only the independently
replayable local coefficient equalities enter. No CRT basis or reduction
of an actual candidate tableau is assumed. -/
def aaResidueZW_of_locals (data : AALocalZWReceipts) : AAResidueZWReceipts := Classical.choice (by
  obtain ⟨fInv,K⟩ := isUnit_iff_exists_inv.mp (aaGlobalFLeader_unit data)
  have f : fInv*aaResFCoeffs (Fin.last 30)=1 := by rwa [mul_comm]
  obtain ⟨qInv,J⟩ := isUnit_iff_exists_inv.mp (aaGlobalQLeader_unit fInv f data)
  have q : qInv*aaResQCoeffs fInv (Fin.last 3)=1 := by rwa [mul_comm]
  exact ⟨⟨fInv,f,qInv,q,aaGlobalZW_top f qInv q data⟩⟩)

#print axioms aaGlobalZW_top
#print axioms aaResidueZW_of_locals

end
end RKResearch.Certified.MixedResidue.AAFour
end
