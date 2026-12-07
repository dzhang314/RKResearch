module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentPrincipalPower
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentChartResidue
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Span

@[expose] public section

/-! Principal-power jets are ordinary quotient-ring equalities.
Naturality of the finite moment read then transports every head,
slot, determinant and Segre expression simultaneously, with no
per-monomial remainder table or valuation-discreteness assumption. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open PrincipalPower

variable {R S : Type*} [CommRing R] [CommRing S]

abbrev JetRing (x : R) (n : ℕ) := R ⧸ Ideal.span ({x^n}:Set R)

def jetMap (x : R) (n : ℕ) : R→+*JetRing x n :=
  Ideal.Quotient.mk (Ideal.span ({x^n}:Set R))

theorem near_iff_jet (x : R) (n : ℕ) (a b : R) :
    Near x n a b ↔ jetMap x n a=jetMap x n b := by
  rw [Near,jetMap,Ideal.Quotient.mk_eq_mk_iff_sub_mem,Ideal.mem_span_singleton]

theorem jet_power_zero (x : R) (n : ℕ) : (jetMap x n x)^n=0 := by
  rw [←map_pow,←map_zero (jetMap x n)]
  apply (near_iff_jet x n (x^n) 0).1
  exact ⟨1,by simp⟩

theorem head_jet_eq (x : R) (n : ℕ) (h k : Head4 R)
    (e0 : Near x n h.h0 k.h0) (e1 : Near x n h.h1 k.h1)
    (e2 : Near x n h.h2 k.h2) (e3 : Near x n h.h3 k.h3) :
    h.map (jetMap x n)=k.map (jetMap x n) := by
  apply Head4.eq_fields
  · exact (near_iff_jet x n _ _).1 e0
  · exact (near_iff_jet x n _ _).1 e1
  · exact (near_iff_jet x n _ _).1 e2
  · exact (near_iff_jet x n _ _).1 e3

theorem readPair_jet_eq (x : R) (n : ℕ) (l l' r r' : Head4 R)
    (hl : l.map (jetMap x n)=l'.map (jetMap x n))
    (hr : r.map (jetMap x n)=r'.map (jetMap x n)) :
    (readPair l r).map (jetMap x n)=(readPair l' r').map (jetMap x n) := by
  simp only [map_readPair,hl,hr]

theorem zRead_jet_eq (x : R) (n : ℕ) (u u' : R)
    (l0 l0' l1 l1' r0 r0' r1 r1' : Head4 R)
    (hu : Near x n u u')
    (hl0 : l0.map (jetMap x n)=l0'.map (jetMap x n))
    (hl1 : l1.map (jetMap x n)=l1'.map (jetMap x n))
    (hr0 : r0.map (jetMap x n)=r0'.map (jetMap x n))
    (hr1 : r1.map (jetMap x n)=r1'.map (jetMap x n)) :
    (zRead u l0 l1 r0 r1).map (jetMap x n)=(zRead u' l0' l1' r0' r1').map (jetMap x n) := by
  simp only [map_zRead,(near_iff_jet x n u u').1 hu,hl0,hl1,hr0,hr1]

theorem chart_jet_cofactors (x : R) (n : ℕ) (u u' a a' b b' : R)
    (h h' rh rh' rz rz' : Head4 R)
    (hu : Near x n u u') (ha : Near x n a a') (hb : Near x n b b')
    (hh : h.map (jetMap x n)=h'.map (jetMap x n))
    (hr : rh.map (jetMap x n)=rh'.map (jetMap x n))
    (hz : rz.map (jetMap x n)=rz'.map (jetMap x n)) :
    (cofactors (chartCols u a b h rh rz)).map (jetMap x n)=
      (cofactors (chartCols u' a' b' h' rh' rz')).map (jetMap x n) := by
  simp only [map_cofactors,map_chartCols,(near_iff_jet x n u u').1 hu,
    (near_iff_jet x n a a').1 ha,(near_iff_jet x n b b').1 hb,hh,hr,hz]

theorem chart_jet_segre (x : R) (n : ℕ) (u u' a a' b b' : R)
    (h h' rh rh' rz rz' : Head4 R)
    (hu : Near x n u u') (ha : Near x n a a') (hb : Near x n b b')
    (hh : h.map (jetMap x n)=h'.map (jetMap x n))
    (hr : rh.map (jetMap x n)=rh'.map (jetMap x n))
    (hz : rz.map (jetMap x n)=rz'.map (jetMap x n)) :
    Near x n (segre (cofactors (chartCols u a b h rh rz)))
      (segre (cofactors (chartCols u' a' b' h' rh' rz'))) := by
  apply (near_iff_jet x n _ _).2
  simp only [map_segre,chart_jet_cofactors x n u u' a a' b b' h h' rh rh' rz rz'
    hu ha hb hh hr hz]

theorem residue_of_principal_near (f : R→+*S) (x : R) (n : ℕ) (a b : R)
    (small : f x=0) (positive : 0<n) (near : Near x n a b) : f a=f b := by
  obtain ⟨q,e⟩:=near
  have h:=congrArg f e
  simp only [map_sub,map_mul,map_pow,small,zero_pow (Nat.ne_of_gt positive),zero_mul] at h
  exact sub_eq_zero.mp h

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
