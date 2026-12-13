module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ExplicitCenterZFactor
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! A formal explicit-time variable, distinct from the live tape
variable. In the centered case, comparison of coefficients of
t*Zdiv=t³*Carrier determines the second explicit slot. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open Polynomial SmallProjectiveCubicCut
variable {R U : Type*} [CommRing R] [CommRing U]

theorem quadratic_I3_Z_explicit_value_map (f : R→+*U) (t m n l Q2 Lx Lz P F : R)
    (a b : Pair R) (h : Fin 3→R) :
    f (quadraticI3ZExplicitValue t m n l Q2 Lx Lz P F a b h)=
      quadraticI3ZExplicitValue (f t) (f m) (f n) (f l) (f Q2) (f Lx) (f Lz) (f P) (f F)
        (archiveMapPair f a) (archiveMapPair f b) (fun i=>f (h i)) := by
  let e:=quadraticI3ExplicitEO t m n l Q2 Lx Lz P F a b h
  let e':=quadraticI3ExplicitEO (f t) (f m) (f n) (f l) (f Q2) (f Lx) (f Lz) (f P) (f F)
    (archiveMapPair f a) (archiveMapPair f b) (fun i=>f (h i))
  have em : ((f e.1.1,f e.1.2),(f e.2.1,f e.2.2))=e' :=
    quadratic_I3_explicit_eo_map f t m n l Q2 Lx Lz P F a b h
  have E0 : f e.1.1=e'.1.1 := congrArg (fun q : (U×U)×(U×U)=>q.1.1) em
  have E1 : f e.1.2=e'.1.2 := congrArg (fun q : (U×U)×(U×U)=>q.1.2) em
  have O1 : f e.2.2=e'.2.2 := congrArg (fun q : (U×U)×(U×U)=>q.2.2) em
  let E:=e.1.1+t*e.1.2
  let E':=e'.1.1+f t*e'.1.2
  have he : f E=E' := by simp only [E,E',map_add,map_mul,E0,E1]
  change f (quadraticI3ExplicitZTail h (t*m) (m-t*n) m E (3*e.2.2-m*e.1.2+n*E))=
    quadraticI3ExplicitZTail (fun i=>f (h i)) (f t*f m) (f m-f t*f n) (f m) E'
      (3*e'.2.2-f m*e'.1.2+f n*E')
  simp only [quadraticI3ExplicitZTail,map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat,he,E1,O1]

noncomputable def quadraticI3FormalZ (m n l Q2 Lx Lz P F : R) (a b : Pair R)
    (h : Fin 3→R) : R[X] :=
  quadraticI3ZExplicitValue X (C m) (C n) (C l) (C Q2) (C Lx) (C Lz) (C P) (C F)
    (archiveMapPair C a) (archiveMapPair C b) (fun i=>C (h i))

theorem quadratic_I3_formal_Z_eval (t m n l Q2 Lx Lz P F : R) (a b : Pair R) (h : Fin 3→R) :
    (quadraticI3FormalZ m n l Q2 Lx Lz P F a b h).eval t=
      quadraticI3ZExplicitValue t m n l Q2 Lx Lz P F a b h := by
  rcases a with ⟨ax,az⟩
  rcases b with ⟨bx,bz⟩
  simpa only [quadraticI3FormalZ,coe_evalRingHom,eval_X,eval_C,archiveMapPair] using
    quadratic_I3_Z_explicit_value_map (evalRingHom t) X (C m) (C n) (C l) (C Q2)
      (C Lx) (C Lz) (C P) (C F) (archiveMapPair C (⟨ax,az⟩:Pair R))
      (archiveMapPair C (⟨bx,bz⟩:Pair R)) (fun i=>C (h i))

theorem quadratic_I3_formal_Z_map (f : R→+*U) (m n l Q2 Lx Lz P F : R) (a b : Pair R)
    (h : Fin 3→R) :
    (quadraticI3FormalZ m n l Q2 Lx Lz P F a b h).map f=
      quadraticI3FormalZ (f m) (f n) (f l) (f Q2) (f Lx) (f Lz) (f P) (f F)
        (archiveMapPair f a) (archiveMapPair f b) (fun i=>f (h i)) := by
  simpa only [quadraticI3FormalZ,coe_mapRingHom,map_X,map_C,archiveMapPair] using
    quadratic_I3_Z_explicit_value_map (mapRingHom f) X (C m) (C n) (C l) (C Q2)
      (C Lx) (C Lz) (C P) (C F) (archiveMapPair C a) (archiveMapPair C b) (fun i=>C (h i))

def quadraticI3CenterZCommon (k u l Lx Lz P F : R) : R :=
  quadraticI3CenterZCarrier 0 k u 1 0 l Lx Lz P F ⟨0,1⟩ ⟨0,1⟩

private theorem i3_center_Z_carrier_map (f : R→+*U) (t k u m n l Lx Lz P F : R) (a b : Pair R) :
    f (quadraticI3CenterZCarrier t k u m n l Lx Lz P F a b)=
      quadraticI3CenterZCarrier (f t) (f k) (f u) (f m) (f n) (f l) (f Lx) (f Lz) (f P) (f F)
        (archiveMapPair f a) (archiveMapPair f b) := by
  simp [quadraticI3CenterZCarrier,quadraticI3ZExplicitTerminal,quadraticI3CenterZCoeffs,
    quadraticI3CenterZMassShift,quadraticI3FinishOpeningsAt,quadraticI3SuffixHead,
    quadraticI3SuffixFromBands,quadraticI3SuffixBands,archiveMapPair,map_ofNat]

private theorem i3_center_Z_carrier_head (k u m n l Lx Lz P F : R) (a b : Pair R) :
    quadraticI3CenterZCarrier 0 k u m n l Lx Lz P F a b=
      m^3*(a.z*b.z)*quadraticI3CenterZCommon k u l Lx Lz P F := by
  norm_num [quadraticI3CenterZCarrier,quadraticI3CenterZCommon,quadraticI3FinishOpeningsAt] <;> ring

theorem quadratic_I3_formal_Z_center_coeff_two (k u m n l Lx Lz P F : R) (a b : Pair R) :
    (quadraticI3FormalZ m n l ((k+3)*l) Lx Lz P F a b (quadraticI3CenterZCoeffs k u)).coeff 2=
      m^3*(a.z*b.z)*quadraticI3CenterZCommon k u l Lx Lz P F := by
  let Z:=quadraticI3FormalZ m n l ((k+3)*l) Lx Lz P F a b (quadraticI3CenterZCoeffs k u)
  let J:=quadraticI3CenterZCarrier (X:R[X]) (C k) (C u) (C m) (C n) (C l) (C Lx) (C Lz) (C P) (C F)
    (archiveMapPair C a) (archiveMapPair C b)
  have hQ : C ((k+3)*l)=(C k+3)*C l := by rw [map_mul,map_add,map_ofNat]
  have hh : (fun i=>C (quadraticI3CenterZCoeffs k u i))=quadraticI3CenterZCoeffs (C k) (C u) := by
    funext i
    fin_cases i <;> simp [quadraticI3CenterZCoeffs,map_ofNat]
  have ex : X*Z=X^3*J := by
    simp only [Z,quadraticI3FormalZ,hQ,hh]
    exact quadratic_I3_center_Z_exact (X:R[X]) (C k) (C u) (C m) (C n) (C l)
      (C Lx) (C Lz) (C P) (C F) (archiveMapPair C a) (archiveMapPair C b)
  have ha : (X*Z).coeff 3=Z.coeff 2 := coeff_X_mul _ 2
  have hb : (X^3*J).coeff 3=J.coeff 0 := coeff_X_pow_mul _ 3 0
  have e : Z.coeff 2=J.coeff 0 := by rw [←ha,ex,hb]
  let f : R[X]→+*R:=constantCoeff
  have fX : f (X:R[X])=0 := by simp [f]
  have fC (x : R) : f (C x)=x := coeff_C_zero
  have hJ : J.coeff 0=quadraticI3CenterZCarrier 0 k u m n l Lx Lz P F a b := by
    change f (quadraticI3CenterZCarrier (X:R[X]) (C k) (C u) (C m) (C n) (C l) (C Lx) (C Lz)
      (C P) (C F) (archiveMapPair C a) (archiveMapPair C b))=_
    rw [i3_center_Z_carrier_map]
    cases a
    cases b
    simp only [fX,fC,archiveMapPair]
  change Z.coeff 2=_
  rw [e,hJ,i3_center_Z_carrier_head]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
