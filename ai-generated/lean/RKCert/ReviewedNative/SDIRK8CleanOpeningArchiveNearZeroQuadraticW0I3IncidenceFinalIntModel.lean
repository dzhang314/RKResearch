module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IncidenceWidthThree
public import RKCert.ReviewedNative.ValuationTimeJetFromCoefficients
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! Exact integer coefficient model of the final W=0 incidence.
A and W are read at the target width; Z is read one slot deeper,
then shifted by coefficient index (no quotient cancellation).
The final zero remains to be checked in the finite model. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open Polynomial MonicCoefficientModel SmallProjectiveCubicCut
open VerticalHistorical (I38JetModel i38JetMk i38JetMap i38_jet_lift_const i38_jet_lift_gen
  i38_jet_map_coeff i38_jet_mk_of_coeff i38_jet_mk_nil i38_jet_mk_zero_iff)
open scoped BigOperators

def quadraticI3FinalIntTail : Fin 4→ℤ := ![-1,0,10,0]

abbrev QuadraticI3FinalIntRadical := MonicCoefficientModel.Model (n:=3) quadraticI3FinalIntTail
abbrev QuadraticI3FinalIntJet (n : ℕ) := I38JetModel QuadraticI3FinalIntRadical n

noncomputable def quadraticI3FinalIntTime (n : ℕ) : QuadraticI3FinalIntJet n :=
  MonicCoefficientModel.generator

noncomputable def quadraticI3FinalIntRad (n : ℕ) : QuadraticI3FinalIntJet n :=
  MonicCoefficientModel.constant (MonicCoefficientModel.generator (m:=quadraticI3FinalIntTail))

noncomputable def quadraticI3FinalIntRow (n : ℕ) (i : Fin 3) : Pair (QuadraticI3FinalIntJet n) :=
  quadraticW0I3IncidenceCoreRow (n+1) (quadraticI3FinalIntTime n) (quadraticI3FinalIntRad n)
    (quadraticW0Den:QuadraticI3FinalIntJet n) i

noncomputable def quadraticI3FinalIntZ (n : ℕ) (i : Fin 3) : QuadraticI3FinalIntJet n :=
  MonicCoefficientModel.ofCoeffs (fun j : Fin (n+1)=>
    MonicCoefficientModel.coeff (quadraticI3FinalIntRow (n+1) i).z j.succ)

noncomputable def quadraticI3FinalIntWedge (n : ℕ) (i j : Fin 3) : QuadraticI3FinalIntJet n :=
  quadraticW0I3IncidenceCoreWedge (n+1) (quadraticI3FinalIntTime n) (quadraticI3FinalIntRad n) i j

noncomputable def quadraticI3FinalInt (n : ℕ) : QuadraticI3FinalIntJet n :=
  quadraticI3SignedShort (fun i=>(quadraticI3FinalIntRow n i).x) (quadraticI3FinalIntZ n) (quadraticI3FinalIntWedge n)

variable {K : Type*} [Field K] [CharZero K]

noncomputable def quadraticI3FinalIntRead (a b : K) (ha : a^2=2) (hb : b^2=3) :
    QuadraticI3FinalIntRadical→+*K :=
  MonicCoefficientModel.lift (Int.castRingHom K) (a+b) (by
    have h:=biquad_modulus_vanishes a b ha hb
    simp only [biquadraticModulus,eval₂_add,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_X,
      eval₂_ofNat,eval₂_one,map_ofNat] at h
    change ((X:ℤ[X])^4-(∑ j : Fin 4,C (quadraticI3FinalIntTail j)*X^j.val)).eval₂
      (Int.castRingHom K) (a+b)=0
    rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_finsetSum,Fin.sum_univ_four]
    norm_num [quadraticI3FinalIntTail,eval₂_mul,eval₂_pow,eval₂_C,eval₂_X,
      Int.coe_castRingHom,Fin.val_ofNat]
    linear_combination h)

private theorem i3_final_int_reads (a b : K) (ha : a^2=2) (hb : b^2=3) (n : ℕ) :
    let f:=quadraticI3FinalIntRead a b ha hb
    let e:=i38JetMap f n
    let m:=i38JetMk K n
    e (quadraticI3FinalIntTime n)=m (X:K[X]) ∧
      e (quadraticI3FinalIntRad n)=m (C (a+b)) ∧
      e (quadraticW0Den:QuadraticI3FinalIntJet n)=m (C (quadraticW0Den:K)) := by
  let f:=quadraticI3FinalIntRead a b ha hb
  let e:=i38JetMap f n
  let m:=i38JetMk K n
  have z : f (MonicCoefficientModel.generator (m:=quadraticI3FinalIntTail))=a+b :=
    MonicCoefficientModel.lift_generator _ _ _
  refine ⟨?_,?_,?_⟩
  · change i38JetMap f n (quadraticI3FinalIntTime n)=m (X:K[X])
    unfold quadraticI3FinalIntTime i38JetMap
    exact i38_jet_lift_gen _ _ _
  · change i38JetMap f n (quadraticI3FinalIntRad n)=m (C (a+b))
    rw [quadraticI3FinalIntRad,i38JetMap,i38_jet_lift_const]
    simp only [RingHom.comp_apply,z]
    rfl
  · change e (quadraticW0Den:QuadraticI3FinalIntJet n)=m (C (quadraticW0Den:K))
    calc
      _=(quadraticW0Den:VerticalHistorical.I38JetQuotient K n) := map_natCast e _
      _=_ := (map_natCast (m.comp (C:K→+*K[X])) quadraticW0Den).symm

omit [CharZero K] in
private theorem i3_final_mk_nil16 (n : ℕ) (bound : (n+1:ℕ)≤16) :
    (i38JetMk K n (X:K[X]))^16=0 := by
  have h:=i38_jet_mk_nil (K:=K) n
  rw [show (16:ℕ)=(n+1)+(16-(n+1)) from (Nat.add_sub_of_le bound).symm,pow_add,h,zero_mul]

theorem actual_quadratic_I3_final_int_row_read (a b : K) (ha : a^2=2) (hb : b^2=3)
    (n : ℕ) (bound : (n+1:ℕ)≤16) (i : Fin 3) :
    let f:=quadraticI3FinalIntRead a b ha hb
    archiveMapPair (i38JetMk K n) (quadraticW0I3IncidencePolynomialRows a b i)=
      archiveMapPair (i38JetMap f n) (quadraticI3FinalIntRow n i) := by
  let m:=i38JetMk K n
  let e:=i38JetMap (quadraticI3FinalIntRead a b ha hb) n
  let t:=m (X:K[X])
  let z:=m (C (a+b))
  let d:=m (C (quadraticW0Den:K))
  obtain ⟨ht,hz,hd⟩:=i3_final_int_reads a b ha hb n
  calc
    _=quadraticW0I3IncidenceCoreRow 16 t z d i :=
      quadratic_W0_I3_core_row_map m 16 X (C (a+b)) (C (quadraticW0Den:K)) i
    _=quadraticW0I3IncidenceCoreRow (n+1) t z d i :=
      quadratic_W0_I3_core_row_clip t z d 16 (n+1) (i3_final_mk_nil16 n bound) (i38_jet_mk_nil (K:=K) n) i
    _=_ := by
      symm
      change archiveMapPair e (quadraticW0I3IncidenceCoreRow (n+1) (quadraticI3FinalIntTime n)
        (quadraticI3FinalIntRad n) (quadraticW0Den:QuadraticI3FinalIntJet n) i)=_
      rw [quadratic_W0_I3_core_row_map,ht,hz,hd]

theorem actual_quadratic_I3_final_int_z_read (a b : K) (ha : a^2=2) (hb : b^2=3)
    (n : ℕ) (bound : (n+2:ℕ)≤16) (i : Fin 3) :
    let f:=quadraticI3FinalIntRead a b ha hb
    i38JetMk K n (quadraticW0I3IncidencePolynomialRows a b i).z.divX=
      i38JetMap f n (quadraticI3FinalIntZ n i) := by
  let f:=quadraticI3FinalIntRead a b ha hb
  let P:=(quadraticW0I3IncidencePolynomialRows a b i).z
  let q:=(quadraticI3FinalIntRow (n+1) i).z
  have em:=actual_quadratic_I3_final_int_row_read a b ha hb (n+1) bound i
  have e:=congrArg (fun p : Pair (VerticalHistorical.I38JetQuotient K (n+1))=>p.z) em
  have ep : i38JetMk K (n+1) P=i38JetMap f (n+1) q := e
  have fit (j : Fin (n+1)) : (P.divX).coeff j.val=f (MonicCoefficientModel.coeff (quadraticI3FinalIntZ n i) j) := by
    rw [coeff_divX,quadraticI3FinalIntZ,coeff_ofCoeffs]
    exact i38_jet_map_coeff f (n+1) P q ep j.succ
  have ee := i38_jet_mk_of_coeff (RingHom.id K) f P.divX (quadraticI3FinalIntZ n i)
    (fun j=>show (P.divX).coeff j.val=_ from fit j)
  simpa only [Polynomial.map_id] using ee

theorem actual_quadratic_I3_final_int_wedge_read (a b : K) (ha : a^2=2) (hb : b^2=3)
    (n : ℕ) (bound : (n+1:ℕ)≤16) (i j : Fin 3) :
    let f:=quadraticI3FinalIntRead a b ha hb
    i38JetMk K n (quadraticW0I3IncidenceCoreWedge 16 (X:K[X]) (C (a+b)) i j)=
      i38JetMap f n (quadraticI3FinalIntWedge n i j) := by
  let m:=i38JetMk K n
  let e:=i38JetMap (quadraticI3FinalIntRead a b ha hb) n
  let t:=m (X:K[X])
  let z:=m (C (a+b))
  obtain ⟨ht,hz,_⟩:=i3_final_int_reads a b ha hb n
  calc
    _=quadraticW0I3IncidenceCoreWedge 16 t z i j := quadratic_W0_I3_core_wedge_map m 16 X (C (a+b)) i j
    _=quadraticW0I3IncidenceCoreWedge (n+1) t z i j :=
      quadratic_W0_I3_core_wedge_clip t z 16 (n+1) (i3_final_mk_nil16 n bound) (i38_jet_mk_nil (K:=K) n) i j
    _=_ := by
      symm
      change e (quadraticW0I3IncidenceCoreWedge (n+1) (quadraticI3FinalIntTime n) (quadraticI3FinalIntRad n) i j)=_
      rw [quadratic_W0_I3_core_wedge_map,ht,hz]

theorem actual_quadratic_I3_final_int_read (a b : K) (ha : a^2=2) (hb : b^2=3) (n : ℕ) (bound : (n+2:ℕ)≤16) :
    let f:=quadraticI3FinalIntRead a b ha hb
    i38JetMk K n (quadraticW0I3IncidenceFinalCore a b)=i38JetMap f n (quadraticI3FinalInt n) := by
  let m:=i38JetMk K n
  let e:=i38JetMap (quadraticI3FinalIntRead a b ha hb) n
  have le : (n+1:ℕ)≤16 := by omega
  have A (i : Fin 3) : m (quadraticW0I3IncidencePolynomialRows a b i).x=e (quadraticI3FinalIntRow n i).x := by
    have g:=congrArg (fun p : Pair (VerticalHistorical.I38JetQuotient K n)=>p.x)
      (actual_quadratic_I3_final_int_row_read a b ha hb n le i)
    change m (quadraticW0I3IncidencePolynomialRows a b i).x=e (quadraticI3FinalIntRow n i).x at g
    exact g
  have Z (i : Fin 3) : m (quadraticW0I3IncidencePolynomialRows a b i).z.divX=e (quadraticI3FinalIntZ n i) :=
    actual_quadratic_I3_final_int_z_read a b ha hb n bound i
  have W (i j : Fin 3) : m (quadraticW0I3IncidenceCoreWedge 16 (X:K[X]) (C (a+b)) i j)=
      e (quadraticI3FinalIntWedge n i j) :=
    actual_quadratic_I3_final_int_wedge_read a b ha hb n le i j
  rw [map_add] at W
  change m (quadraticW0I3IncidenceFinalCore a b)=e (quadraticI3FinalInt n)
  simp only [quadraticW0I3IncidenceFinalCore,quadraticI3FinalInt,quadraticI3SignedShort,map_mul,map_add,map_sub,A,Z,W]

theorem actual_quadratic_I3_final_fit_of_int_zero (a b : K) (ha : a^2=2) (hb : b^2=3)
    (n : ℕ) (bound : (n+2:ℕ)≤16) (h : quadraticI3FinalInt n=0) :
    (X:K[X])^(n+1)∣quadraticW0I3IncidenceFinalCore a b := by
  apply (i38_jet_mk_zero_iff (n:=n) _).mp
  rw [actual_quadratic_I3_final_int_read a b ha hb n bound,h,map_zero]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
