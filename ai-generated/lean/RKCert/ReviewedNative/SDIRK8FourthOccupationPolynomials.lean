module

public import RKCert.ReviewedNative.SDIRK8FourthOccupationCircuit
public import RKCert.ReviewedNative.SDIRK8Split337PolynomialData
public import RKCert.ReviewedNative.SplitFibreProjection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Primitive.Occupied

open Polynomial IntegerPolyRootReplay
open RKResearch.Certified.Graded.NativePencilProjection
open RegularClock RegularClock.FrontClock

local notation "val" => IntegerPolyRootReplay.eval

def poleData : Fin 3 → ZP :=
  ![[-2,1,4],[-4,-6,16,14,-9,1],[2,1,-8,2]]

noncomputable def polePolynomial (j : Fin 3) : ZPoly := val (poleData j) (X:ZPoly)

theorem pole_read {K : Type*} [Field K] (u : K) (j : Fin 3) :
    zEval u (polePolynomial j)=openingPole u j := by
  unfold polePolynomial
  rw [IntegerPolyRootReplay.Kronecker.map_horner,show zEval u X=u from Polynomial.eval₂_X _ _]
  fin_cases j <;> norm_num [poleData,openingPole,IntegerPolyRootReplay.eval] <;> ring

/-- Swapping the tensor axes makes (u) the projection coordinate.
The following equality checks the transpose against the public carrier. -/
def transposeData : List ZP :=
  [[-12,60,-119,120,-65,18,-2],[264,-1488,3410,-4018,2522,-798,100],
   [-1728,11952,-33576,48000,-36000,13392,-1944],
   [3456,-36864,141216,-260160,243552,-110592,19200],
   [0,34560,-240000,647040,-813360,476640,-103200],
   [0,0,115200,-639360,1239840,-1032480,296640],
   [0,0,0,161280,-685440,967680,-403200],[0,0,0,0,80640,-241920,161280]]

theorem transpose_read {R : Type*} [CommRing R] (g u : R) :
    Split337.tensorRead u g transposeData=Split337.carrier g u := by
  simp only [Split337.tensorRead,Split337.carrier,transposeData,Split337.carrierData,
    List.map_cons,List.map_nil,KroneckerSource.horner,IntegerPolyRootReplay.eval]
  ring

noncomputable def carrierPolynomial : TPoly := Split337.tensorPolynomial transposeData

theorem carrier_read {K : Type*} [Field K] (u g : K) :
    tEval u g carrierPolynomial=Split337.carrier g u := by
  change (Split337.tensorPolynomial transposeData).eval₂ (zEval u) g=_
  have x : zEval u (X:ZPoly)=u := Polynomial.eval₂_X _ _
  rw [←Polynomial.eval_map,Split337.polynomial_map,x]
  let e := Polynomial.evalRingHom g
  change e (KroneckerSource.horner X (transposeData.map (fun a=>C (val a u))))=_
  rw [RegularClock.FrontClock.map_nested]
  simpa only [e,Polynomial.coe_evalRingHom,Polynomial.eval_X,Polynomial.eval_C,
    List.map_map,Function.comp_def,Split337.tensorRead] using transpose_read g u

private theorem hornerDegree {R : Type*} [CommRing R] (p : List R) :
    (KroneckerSource.horner (X:R[X]) (p.map C)).natDegree≤p.length-1 := by
  induction p with
  | nil=>simp [KroneckerSource.horner]
  | cons a p ih=>
    cases p with
    | nil=>simp [KroneckerSource.horner]
    | cons b q=>
      have h:=natDegree_add_le_of_le (natDegree_C a).le (natDegree_mul_le_of_le natDegree_X_le ih)
      apply h.trans
      simp only [List.length_cons]
      omega

theorem carrier_degree : carrierPolynomial.natDegree≤7 := by
  have h := hornerDegree (transposeData.map (fun a => val a (X:ZPoly)))
  have len : transposeData.length-1=7 := rfl
  simpa only [carrierPolynomial,Split337.tensorPolynomial,List.map_map,Function.comp_def,
    List.length_map,len] using h

noncomputable def clockPolynomial (rev : Bool) (j : Fin 3) : TPoly :=
  rawFourthClockRow rev X (C X) (C X) (1+(j.val:TPoly)*C X)

theorem map_clockPolynomial {R : Type*} [CommRing R] (e : ZPoly→+*R) (rev : Bool) (j : Fin 3) :
    (clockPolynomial rev j).map e=rawFourthClockRow rev (X:R[X]) (C (e X)) (C (e X))
      (1+(j.val:R[X])*C (e X)) := by
  change Polynomial.mapRingHom e (clockPolynomial rev j)=_
  simp only [clockPolynomial,map_rawFourthClockRow,map_one,map_add,map_mul,map_natCast,
    Polynomial.coe_mapRingHom,Polynomial.map_X,Polynomial.map_C]

theorem clock_read {K : Type*} [Field K] (u g : K) (rev : Bool) (j : Fin 3) :
    tEval u g (clockPolynomial rev j)=rawFourthClockRow rev g u u (1+(j.val:K)*u) := by
  change (clockPolynomial rev j).eval₂ (zEval u) g=_
  rw [←Polynomial.eval_map,map_clockPolynomial,show zEval u X=u from Polynomial.eval₂_X _ _]
  change Polynomial.evalRingHom g (rawFourthClockRow rev X (C u) (C u) (1+((j.val:ℕ):K[X])*C u))=_
  simp only [map_rawFourthClockRow,map_one,map_add,map_mul,map_natCast,Polynomial.coe_evalRingHom,
    Polynomial.eval_X,Polynomial.eval_C]

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Primitive.Occupied
