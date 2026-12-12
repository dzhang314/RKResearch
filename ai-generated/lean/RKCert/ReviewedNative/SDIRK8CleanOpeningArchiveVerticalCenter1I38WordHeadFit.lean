module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveHistoricalWordTwoHead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38CofactorWindow

@[expose] public section

/-! The stripped determinant head follows from just the first
three ordinary word slots and the constant stripped q. The
mapped scalar is kept separate from the exact zero checks. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial
open VerticalCenter1Model (centerOneCubic)

variable {R S : Type*} [CommRing R] [CommRing S]

theorem i38_word_window_two_zero (a u w : R) (inverse : w*(1470:R)=1)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0) (B : A01Window) (P : R[X])
    (fit : A01WindowFits a u w 3 B P)
    (zero : ∀j<2,A01SameAtCommonScale (B j) (a01ScaledCast 0)) :
    (X:R[X])^2∣P := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  rw [←fit j (lt_trans hj (by decide : 2<3))]
  exact (a01_same_at_common_scale_read a u w inverse clean cubic _ _ (zero j hj)).trans
    (by rw [a01_unit_read_cast,Int.cast_zero])

def i38WordHeadFromSlots (a u w : R) (q : Fin 4→A01Scaled)
    (E O : Fin 3→A01Scaled) : R :=
  historicalInternalWordHead a u 1 (fun i=>a01UnitRead a u w (q i))
    (fun i=>a01UnitRead a u w (E i)) (fun i=>a01UnitRead a u w (O i))

theorem i38_word_head_from_slots_map (f : R→+*S) (a u w : R) (q : Fin 4→A01Scaled)
    (E O : Fin 3→A01Scaled) :
    f (i38WordHeadFromSlots a u w q E O)=i38WordHeadFromSlots (f a) (f u) (f w) q E O := by
  simp only [i38WordHeadFromSlots,historical_internal_word_head_map,map_one,
    a01UnitRead,map_mul,map_pow,map_ofNat,a01_six_read_map]

theorem i38_historical_word_head_fit (a u w : R) (inverse : w*(1470:R)=1)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0)
    (G U V : R[X]) (Q : Fin 4→R[X]) (q : Fin 4→A01Scaled) (E O : Fin 3→A01Window)
    (g0 : G.eval 0=a) (u0 : U.eval 0=u) (v0 : V.eval 0=1)
    (q0 : ∀k,a01UnitRead a u w (q k)=(Q k).eval 0)
    (efit : ∀i,A01WindowFits a u w 3 (E i) (historicalOrdinaryE G V (historicalSixPairs G U V Q) i))
    (ofit : ∀i,A01WindowFits a u w 3 (O i) (historicalOrdinaryO G V (historicalSixPairs G U V Q) i))
    (ezero : ∀i j,j < 2→A01SameAtCommonScale (E i j) (a01ScaledCast 0))
    (ozero : ∀i j,j < 2→A01SameAtCommonScale (O i j) (a01ScaledCast 0)) :
    (∀i,(X:R[X])^2∣historicalOrdinaryE G V (historicalSixPairs G U V Q) i) ∧
    (∀i,(X:R[X])^2∣historicalOrdinaryO G V (historicalSixPairs G U V Q) i) ∧
    (X:R[X])^7∣historicalInternalMinor G U V Q-
      C (i38WordHeadFromSlots a u w q (fun i=>E i 2) (fun i=>O i 2))*X^6 := by
  have he (i : Fin 3) := i38_word_window_two_zero a u w inverse clean cubic _ _ (efit i) (ezero i)
  have ho (i : Fin 3) := i38_word_window_two_zero a u w inverse clean cubic _ _ (ofit i) (ozero i)
  refine ⟨he,ho,?_⟩
  have h:=historical_internal_word_two G U V Q he ho
  have q' : (fun k=>(Q k).eval 0)=fun k=>a01UnitRead a u w (q k) :=
    funext (fun k=>(q0 k).symm)
  have e' : (fun i=>(historicalOrdinaryE G V (historicalSixPairs G U V Q) i).coeff 2)=
      fun i=>a01UnitRead a u w (E i 2) :=
    funext (fun i=>(efit i 2 (by decide)).symm)
  have o' : (fun i=>(historicalOrdinaryO G V (historicalSixPairs G U V Q) i).coeff 2)=
      fun i=>a01UnitRead a u w (O i 2) :=
    funext (fun i=>(ofit i 2 (by decide)).symm)
  dsimp only at h
  rw [g0,u0,v0,q',e',o'] at h
  exact h

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
