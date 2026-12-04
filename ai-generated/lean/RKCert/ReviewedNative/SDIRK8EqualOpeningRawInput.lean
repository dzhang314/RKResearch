module

public import RKCert.ReviewedNative.SDIRK8LegendreDiagonalTransport
public import RKCert.ReviewedNative.SDIRK8FourthPrimitiveScalar
public import RKCert.ReviewedNative.SDIRK8LegendreUncancelledFourth

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.FullFourth
open Polynomial IntegerPolyRootReplay IntegerPolyRootReplay.DiagonalGrid SmallProjectiveCubicCut
open Expressions Donor.Primitive

/-- The two central cofactors of the native Legendre matrix, as straight-line
integral expressions in the diagonal and the two opening ratios. -/
def qF₁ : F :=
  let r:=rowF diagonal .u .v
  .sub (lit 0) (detF (Segre.get Bi.xx (r 0) (r 1) (r 2))
    (Segre.get Bi.zx (r 0) (r 1) (r 2)) (Segre.get Bi.zz (r 0) (r 1) (r 2)))
def qF₂ : F :=
  let r:=rowF diagonal .u .v
  detF (Segre.get Bi.xx (r 0) (r 1) (r 2))
    (Segre.get Bi.xz (r 0) (r 1) (r 2)) (Segre.get Bi.zz (r 0) (r 1) (r 2))

theorem cofactor_values {K : Type*} [Field K] (g u v : K) :
    DiagonalGrid.read g u v qF₁=Uncancelled.q₁ g u v ∧ DiagonalGrid.read g u v qF₂=Uncancelled.q₂ g u v := by
  have row (i : Fin 3) : biRead g u v (rowF diagonal .u .v i)=Uncancelled.matrixRow g u v i:=by
    simpa only [Uncancelled.matrixRow,diagonal_value,DiagonalGrid.read] using row_value g u v diagonal .u .v i
  constructor
  · simp only [Uncancelled.q₁]
    rw [←row 0,←row 1,←row 2]
    simp only [qF₁,DiagonalGrid.read,lit_value,Int.cast_zero,zero_sub,detF,Segre.minor1,Segre.det,Segre.get,biRead]
  · simp only [Uncancelled.q₂]
    rw [←row 0,←row 1,←row 2]
    rfl

variable {R : Type*} [CommRing R]

def sector (g u : R) (e q₁ q₂ : R) (p d : Fin 3→R) (x : R) : R :=
  let y:=g*x
  let n:=num u (x-1);let v:=den u (x-1)
  let l:=1-20*y+90*y^2-140*y^3+70*y^4
  let P:=p 0+p 1*y+p 2*y^2;let D:=d 0+d 1*y+d 2*y^2
  q₁*(e*l*v^2-n*v*P)+q₂*n*(D*v-e*n)

/-- Full front clock rather than a shifted clock: all three donor factors are
retained, so this polynomial may still be used at a donor collision. -/
noncomputable def raw (g u v : R) : R[X] :=
  let f:=DiagonalGrid.read g u v
  sector (C g) (C u) (C (f (massF diagonal .u))) (C (f qF₁)) (C (f qF₂))
    (fun i=>C (f (pF false diagonal .u i))) (fun i=>C (f (dF false diagonal .u i))) X

theorem map_sector {S : Type*} [CommRing S] (φ : R→+*S) (g u e q₁ q₂ : R) (p d : Fin 3→R) (x : R) :
    φ (sector g u e q₁ q₂ p d x)=sector (φ g) (φ u) (φ e) (φ q₁) (φ q₂) (φ ∘ p) (φ ∘ d) (φ x) := by
  simp only [sector,num,den,Donor.Primitive.B,Function.comp_apply,map_mul,map_add,map_sub,map_pow,map_ofNat,map_one]

theorem read_map {S : Type*} [CommRing S] (φ : R→+*S) (g u v : R) (f : F) :
    φ (DiagonalGrid.read g u v f)=DiagonalGrid.read (φ g) (φ u) (φ v) f := by
  induction f with
  | atom p=>exact Kronecker.map_horner φ g p
  | u|v=>rfl
  | add a b x y=>simp only [DiagonalGrid.read,map_add,x,y]
  | sub a b x y=>simp only [DiagonalGrid.read,map_sub,x,y]
  | mul a b x y=>simp only [DiagonalGrid.read,map_mul,x,y]

theorem raw_map {S : Type*} [CommRing S] (φ : R→+*S) (g u v : R) :
    (raw g u v).map φ=raw (φ g) (φ u) (φ v) := by
  simp only [raw]
  rw [←Polynomial.coe_mapRingHom,map_sector]
  simp only [Polynomial.coe_mapRingHom,map_C,map_X,read_map φ,Function.comp_def]

theorem raw_eval {K : Type*} [Field K] (g u v x : K) :
    (raw g u v).eval x=sector g u (Interpolation.mass g u) (Uncancelled.q₁ g u v) (Uncancelled.q₂ g u v)
      (Interpolation.coefP false g u) (Interpolation.coefD false g u) x := by
  simp only [raw]
  rw [←Polynomial.coe_evalRingHom,map_sector]
  simp only [Polynomial.coe_evalRingHom,eval_C,eval_X,Function.comp_def,mass_value,p_value,d_value,
    diagonal_value,DiagonalGrid.read,(cofactor_values g u v).1,(cofactor_values g u v).2]

end RKResearch.Certified.Graded.DepthNine.Legendre.FullFourth
