module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningNormalized
public import RKCert.ReviewedNative.SDIRK8CleanOpeningQuadraticHop
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! The two incidence brackets on the actual signed end of a clean
ordinary opening. The underlying algebra divides neither a site
weight nor the local determinant of the two signed profiles. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open GradedPathHeight ShiftedWords CubicReads RearRead DelayedRatio
open scoped Matrix

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

def oppositeStep (A : Matrix (Fin s) (Fin s) K) (g : K) :=
  g⁻¹ • reverseStep A g

def oppositeShift (A : Matrix (Fin s) (Fin s) K) (g : K) :=
  g⁻¹ • rearShift A g

def signedCoefficients (v : K) : Fin 3→K :=
  ![2*slope v*(1+v)-2*feed v,-2*slope v*(2+v)+4*feed v,2*slope v-feed v]

def signedCorrection (v y : K) :=
  feed v*((y-1)/beta v)-signedCoefficients v 1/2-
    signedCoefficients v 2*(1+y+(y-1)/beta v)/3

def oppositeAccelerator (F : Frame A b g) : Fin s→K :=
  (2:K) • rawHead (oppositeStep A g) (oppositeShift A g) b 1 (F.u/g)

def oppositeFollower (F : Frame A b g) : Fin s→K :=
  oppositeStep A g (oppositeAccelerator F)

omit [CharZero K] in
theorem actual_opposite_accelerator (F : Frame A b g) (ng : g≠0) :
    oppositeAccelerator F = (2/(g^5)) • F.rearHead := by
  unfold oppositeAccelerator oppositeStep oppositeShift
  rw [normalized_accelerator ng,F.genuine_rear_head,smul_smul,div_eq_mul_inv]

omit [CharZero K] in
private theorem opposite_clock_shift (ng : g≠0) (i : Fin s) :
    oppositeClock A g i=1+oppositeShift A g i := by
  change (1-nodes A i)/g=1+g⁻¹*(1-g-nodes A i)
  field_simp [ng]
  ring

private theorem opposite_decomposition (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g) :
    rawDefect (oppositeStep A g) (oppositeShift A g) b 1=oppositeDefect A b g := by
  unfold oppositeStep oppositeShift
  rw [normalized_defect ng,Frame.original_rear_defect A b g
    (actual_first_signed o F.width.le lo g ng hd)]
  funext i
  exact (div_eq_inv_mul _ _).symm

/-- Actual opposite-step relation, not divided by the opening factor. -/
theorem opposite_step_uncancelled (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g) (i : Fin s) :
    (oppositeClock A g i-1)*oppositeDefect A b g i=
      beta (F.u/g)*oppositeStep A g (oppositeDefect A b g) i := by
  let q:=signedSecond A b
  have original:=(F.original_rear_laws o lo ng hd).line
  rw [Frame.original_rear_defect A b g (actual_first_signed o F.width.le lo g ng hd),
    raw_beta_rescale g F.u ng] at original
  have z:=congrFun original i
  change g^2*((1-g-nodes A i)*q i)=(g^2*beta (F.u/g))*reverseStep A g q i at z
  have zw:=mul_left_cancel₀ (pow_ne_zero 2 ng) (z.trans (mul_assoc _ _ _))
  have dq : oppositeDefect A b g=(g^2)⁻¹ • q:=by
    funext j
    exact div_eq_inv_mul _ _
  rw [opposite_clock_shift ng,dq]
  change (1+g⁻¹*(1-g-nodes A i)-1)*((g^2)⁻¹*q i)=
    beta (F.u/g)*(g⁻¹*reverseStep A g ((g^2)⁻¹ • q) i)
  rw [map_smul]
  change (1+g⁻¹*(1-g-nodes A i)-1)*((g^2)⁻¹*q i)=
    beta (F.u/g)*(g⁻¹*((g^2)⁻¹*reverseStep A g q i))
  linear_combination (g⁻¹*(g^2)⁻¹)*zw

/-- The two brackets in the clean-source incidence use these exact
signed physical columns. The first read does not need the factor
guard; the second uses precisely the indicated division by beta. -/
theorem opposite_two_reads (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g) :
    let a:=signedCoefficients (F.u/g)
    let k:=feed (F.u/g)
    (∀i,oppositeAccelerator F i=quadraticMark a (oppositeClock A g i)*b i-k*oppositeDefect A b g i) ∧
    (beta (F.u/g)≠0 → ∀i,oppositeFollower F i=integratedStrictMark a (oppositeClock A g i)*b i-
      signedCorrection (F.u/g) (oppositeClock A g i)*oppositeDefect A b g i) := by
  let n:=oppositeStep A g
  let h:=oppositeShift A g
  let v:=F.u/g
  let q:=oppositeDefect A b g
  let a:=signedCoefficients v
  let k:=feed v
  have normalized:=F.original_rear_laws o lo ng hd
  have seed : n b=h*b:=normalized_seed normalized
  have cubic : (2:K) • n (h*(h*b))=n (n (n b))+h*n (n b):=normalized_cube normalized
  have dq : rawDefect n h b 1=q:=opposite_decomposition F o lo ng hd
  have e : ∀i,oppositeAccelerator F i=quadraticMark a (1+h i)*b i-k*q i:=by
    intro i
    have r:=congrFun dq i
    have z:=congrFun seed i
    change n b i=h i*b i at z
    simp only [rawDefect,one_pow,one_smul,mul_one,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul,Pi.mul_apply] at r
    have rs : rawSlope (1:K) v=slope v:=by simp [rawSlope,slope]
    have rf : rawFeed (1:K) v=feed v:=by simp [rawFeed,feed,rawBeta,beta]
    change 2*(rawSlope 1 v*((h i-v*1)*n b i)-rawFeed 1 v*n (n b) i)=
      quadraticMark (signedCoefficients v) (1+h i)*b i-feed v*q i
    rw [rs,rf,mul_one,z]
    change 2*(slope v*((h i-v)*(h i*b i))-feed v*n (n b) i)=
      ((2*slope v*(1+v)-2*feed v)+(-2*slope v*(2+v)+4*feed v)*(1+h i)+
        (2*slope v-feed v)*(1+h i)^2)*b i-feed v*q i
    linear_combination -(feed v)*r
  refine ⟨fun i=>by simpa only [opposite_clock_shift ng] using e i,?_⟩
  intro live i
  have vector : oppositeAccelerator F=(fun j=>quadraticMark a (1+h j)*b j)-k • q:=funext e
  have m:=quadratic_hop n h b seed cubic a i
  dsimp only at m
  rw [dq] at m
  have step : n q i=((1+h i-1)/beta v)*q i:=by
    have row:=opposite_step_uncancelled F o lo ng hd i
    change (oppositeClock A g i-1)*q i=beta v*n q i at row
    rw [opposite_clock_shift ng] at row
    rw [div_mul_eq_mul_div]
    exact (eq_div_iff live).mpr ((mul_comm _ _).trans row.symm)
  change n (oppositeAccelerator F) i = _
  rw [vector,map_sub,map_smul]
  change n (fun j=>quadraticMark a (1+h j)*b j) i-k*n q i=_
  rw [m,step,opposite_clock_shift ng]
  unfold signedCorrection
  change _=integratedStrictMark a (1+h i)*b i-
    (k*((1+h i-1)/beta v)-a 1/2-a 2*(1+(1+h i)+(1+h i-1)/beta v)/3)*q i
  ring

/-- Eliminate the ordinary weight and the signed defect from one
coordinate without dividing by either or by a two-by-two minor. -/
theorem affine_incidence {R : Type*} [CommRing R]
    {n b q l k t p d e o : R} (E : e=t*b-k*q) (O : o=p*b-d*q) (read : b*n=l*q) :
    n*(k*o-d*e)=l*(t*o-p*e) := by
  rw [E,O]
  linear_combination (k*p-d*t)*read

theorem actual_incidence (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (sourceOnly : ∀i, i≠F.spine.node 0 → D2 A i=0) (opposite : beta (F.u/g)≠0) :
    let v:=F.u/g
    let a:=signedCoefficients v
    ∃l m : K,∀i,
      let y:=oppositeClock A g i
      let e:=oppositeAccelerator F i
      let r:=oppositeFollower F i
      sourceColumn F i*(feed v*r-signedCorrection v y*e)=
        (l+m*y)*(quadraticMark a y*r-integratedStrictMark a y*e) := by
  obtain ⟨l,m,read⟩:=weighted_source_affine F o lo ng hd sourceOnly opposite
  obtain ⟨he,hr⟩:=opposite_two_reads F o lo ng hd
  exact ⟨l,m,fun i=>affine_incidence (he i) (hr opposite i) (read i)⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
