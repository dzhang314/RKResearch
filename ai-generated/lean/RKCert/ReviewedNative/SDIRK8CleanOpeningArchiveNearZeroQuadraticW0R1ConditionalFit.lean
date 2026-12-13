module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R1PhysicalScale
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R1LinearSlots
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0SampleRead
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2BareActualRestore
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Tactic.NormNum

@[expose] public section

/-! Consume supplied exact r1 linear slots in the original W=0
sample. Cancel only the mapped nonzero constant, then restore
the last factor X by polynomial divisibility. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial SmallProjectiveCubicCut
open ArchiveQ0 (rearGuard)
open ArchiveQ0.ExteriorPencil.NormalizedColumns (normalized)
open ArchiveQ0.ExteriorPencil.ConstantColumns (normalized_map)
open VerticalHistorical (i38JetMk i38_jet_mk_eq_iff)

private theorem r1_peeled_map {R S : Type*} [CommRing R] [CommRing S] (f : R→+*S) (g u v : R) :
    f (quadraticW0R12PeeledR1 g u v)=quadraticW0R12PeeledR1 (f g) (f u) (f v) := by
  have d (i j k : Fin 4) :
      f (Segre.det (normalized g u v i) (normalized g u v j) (normalized g u v k))=
        Segre.det (normalized (f g) (f u) (f v) i) (normalized (f g) (f u) (f v) j)
          (normalized (f g) (f u) (f v) k) := by
    rw [quadratic_det_map,normalized_map,normalized_map,normalized_map]
  simp only [quadraticW0R12PeeledR1,rearGuard,map_mul,map_sub,map_pow,map_ofNat,map_one,d]

theorem actual_quadratic_W0_r1_fit_of_linear {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3)
    (fit : ∀ (k : Fin 4) (i : Fin 29),QuadraticW0R1LinearSlotFit k i) :
    let u:=C (1+a)
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let q:=quadraticW0StrippedPolynomial a b ha hb 1
    (X:K[X])^33∣quadraticNormalizedResidual X u v 1-X^3*q := by
  let m:=i38JetMk K 31
  let f:=m.comp (C:K→+*K[X])
  let t:=m (X:K[X])
  let z:=m (C (a+b))
  let w:=z^3-9*z
  let d:=m (C (quadraticW0Den:K))
  let u : K[X]:=C (1+a)
  let v : K[X]:=quadraticJetCentre b (quadraticLiteralJet a b)
  let q:=quadraticW0StrippedPolynomial a b ha hb 1
  let D:=quadraticTapeRead t z quadraticW0R2BareD
  let H:=quadraticTapeRead t z quadraticW0R1BareH
  have hd : (quadraticW0Den:K)≠0 := Nat.cast_ne_zero.mpr (by simp [quadraticW0Den])
  have hu : IsUnit (16*(quadraticW0Den:K)^13) :=
    isUnit_iff_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero _ hd))
  have hs : IsUnit (16*d^13) := by
    simpa only [f,d,RingHom.comp_apply,map_mul,map_pow,map_ofNat] using hu.map f
  have cD : m (C (4-((a+b)^3-9*(a+b))))=4-w := by
    change f (4-((a+b)^3-9*(a+b)))=4-w
    simp only [map_sub,map_mul,map_pow,map_ofNat,RingHom.comp_apply,f,z,w]
  have cH : m (C (12+4*((a+b)^3-9*(a+b))))=12+4*w := by
    change f (12+4*((a+b)^3-9*(a+b)))=12+4*w
    simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,RingHom.comp_apply,f,z,w]
  have hlinear : (4-w)*D+(12+4*w)*H=
      m (C (quadraticW0R1OuterScale:K))*quadraticTapeRead t z quadraticW0R1SmallTape := by
    let P : K[X]:=C (4-((a+b)^3-9*(a+b)))
    let Q : K[X]:=C (12+4*((a+b)^3-9*(a+b)))
    let S : K[X]:=C (quadraticW0R1OuterScale:K)
    let L : K[X]:=quadraticTapeRead X (C (a+b)) quadraticW0R2BareD
    let R : K[X]:=quadraticTapeRead X (C (a+b)) quadraticW0R1BareH
    let N : K[X]:=quadraticTapeRead X (C (a+b)) quadraticW0R1SmallTape
    have e : m (P*L+Q*R)=m (S*N) :=
      congrArg m (quadratic_w0_r1_linear_poly_fit (a+b) (r2_quartic a b ha hb) fit)
    have hp : m P=4-w := cD
    have hq : m Q=12+4*w := cH
    have hl : m L=D := quadratic_tape_map m (X:K[X]) (C (a+b)) quadraticW0R2BareD
    have hr : m R=H := quadratic_tape_map m (X:K[X]) (C (a+b)) quadraticW0R1BareH
    have hn : m N=quadraticTapeRead t z quadraticW0R1SmallTape :=
      quadratic_tape_map m (X:K[X]) (C (a+b)) quadraticW0R1SmallTape
    rw [map_add m (P*L) (Q*R),map_mul m P L,map_mul m Q R,map_mul m S N,hp,hq,hl,hr,hn] at e
    change (4-w)*D+(12+4*w)*H=m S*quadraticTapeRead t z quadraticW0R1SmallTape
    exact e
  have hrestore : t^3*((4-w)*D+(12+4*w)*H)=(16*d^13)*quadraticW0R12PeeledR1 t (m u) (m v) :=
    actual_quadratic_W0_r1_linear_scaled_32 a b ha hb
  have htarget : t^3*((4-w)*D+(12+4*w)*H)=(16*d^13)*(t^2*m q) := by
    rw [hlinear]
    exact quadratic_w0_r1_scaled_target_read m a b ha hb
  have eq : quadraticW0R12PeeledR1 t (m u) (m v)=t^2*m q :=
    hs.mul_left_cancel (hrestore.symm.trans htarget)
  have h32 : (X:K[X])^32∣quadraticW0R12PeeledR1 X u v-X^2*q := by
    apply (i38_jet_mk_eq_iff (n:=31) _ _).mp
    change m (quadraticW0R12PeeledR1 X u v)=m (X^2*q)
    rw [r1_peeled_map,map_mul,map_pow]
    exact eq
  change (X:K[X])^33∣quadraticNormalizedResidual X u v 1-X^3*q
  have hpow : (X:K[X])^33=X*X^32 := pow_succ' (X:K[X]) 32
  have hq : (X:K[X])^3*q=X*(X^2*q) := by
    have ht : (X:K[X])^3=X*X^2 := pow_succ' (X:K[X]) 2
    rw [ht,mul_assoc]
  rw [hpow,quadratic_w0_r12_r1_peel,hq,←mul_sub]
  exact mul_dvd_mul_left (X:K[X]) h32

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
