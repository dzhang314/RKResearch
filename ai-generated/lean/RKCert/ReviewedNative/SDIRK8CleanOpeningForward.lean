module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningSignedIncidence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Original forward accelerator and its first strict step in the
source-only branch, with the initial quadratic factor zero. No
opposite-factor, midstage or nodal nonvanishing is needed here. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open GradedPathHeight ShiftedWords CubicReads DelayedRatio
open scoped Matrix

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

def ordinaryStep (A : Matrix (Fin s) (Fin s) K) (g : K) :=
  g⁻¹ • FrontRead.hop A g

def ordinaryShift (A : Matrix (Fin s) (Fin s) K) (g : K) :=
  g⁻¹ • shift A g

def forwardAccelerator (F : Frame A b g) : Fin s→K :=
  (2:K) • rawHead (ordinaryStep A g) (ordinaryShift A g) 1 1 (F.t/g)

def forwardFollower (F : Frame A b g) : Fin s→K :=
  ordinaryStep A g (forwardAccelerator F)

def forwardCoefficients (u : K) : Fin 3→K :=
  ![(1+u)*(1+2*u)/(2*u^2),(-2-3*u)/(2*u^2),1/(2*u^2)]

def forwardEpsilon (u : K) := 1-forwardCoefficients u 2/3

omit [CharZero K] in
theorem actual_forward_accelerator (F : Frame A b g) (ng : g≠0) :
    forwardAccelerator F = (2/(g^5)) • F.frontHead := by
  unfold forwardAccelerator ordinaryStep ordinaryShift
  rw [normalized_accelerator ng,F.genuine_front_head,smul_smul,div_eq_mul_inv]

omit [CharZero K] in
theorem actual_forward_follower (F : Frame A b g) (ng : g≠0) :
    forwardFollower F = (2/(g^6)) • FrontRead.hop A g F.frontHead := by
  unfold forwardFollower ordinaryStep
  rw [actual_forward_accelerator F ng,LinearMap.smul_apply,map_smul,smul_smul]
  congr 1
  field_simp [ng]

omit [CharZero K] in
private theorem ordinary_clock_shift (ng : g≠0) (i : Fin s) :
    ordinaryClock A g i=1+ordinaryShift A g i := by
  change nodes A i/g=1+g⁻¹*(nodes A i-g*1)
  field_simp [ng]
  ring

theorem forward_epsilon_ne {u : K} (hu : u≠0) (clean : beta u=0) :
    forwardEpsilon u≠0 := by
  intro zero
  change 1-(1/(2*u^2))/3=0 at zero
  field_simp [hu] at zero
  have c : 12*u = -(5:K) := by
    unfold beta at clean
    linear_combination zero+6*clean
  have value : u=-(5:K)/12 := (eq_div_iff (by norm_num)).mpr ((mul_comm _ _).trans c)
  rw [value,beta] at clean
  norm_num at clean

private theorem forward_quadratic_mark {u : K} (hu : u≠0) (clean : beta u=0) (x : K) :
    quadraticMark (signedCoefficients u) x=feed u*quadraticMark (forwardCoefficients u) x := by
  let d:=2*u^2
  let p:=(1+u)*(1+2*u)+(-2-3*u)*x+x^2
  have den : d≠0:=mul_ne_zero (by norm_num) (pow_ne_zero 2 hu)
  have k : feed u=4*u:=by unfold feed;rw [clean,zero_mul,sub_zero]
  have unscale : d*quadraticMark (forwardCoefficients u) x=p := by
    let f:=(1+u)*(1+2*u)
    let h:=-2-3*u
    change d*((f/d)+(h/d)*x+(1/d)*x^2)=f+h*x+x^2
    calc
      _=(f/d)*d+((h/d)*d)*x+((1/d)*d)*x^2:=by ring
      _=_:=by simp only [div_mul_cancel₀ _ den,one_mul]
  have paid : d*quadraticMark (signedCoefficients u) x=(4*u)*p := by
    change (2*u^2)*((2*slope u*(1+u)-2*feed u)+(-2*slope u*(2+u)+4*feed u)*x+
      (2*slope u-feed u)*x^2) = (4*u)*((1+u)*(1+2*u)+(-2-3*u)*x+x^2)
    rw [k]
    unfold slope
    unfold beta at clean
    linear_combination -(4*u*(x-1)*(-3*u+x-1))*clean
  apply mul_left_cancel₀ den
  calc
    _=(4*u)*p:=paid
    _=d*(feed u*quadraticMark (forwardCoefficients u) x):=by rw [←unscale,k];ring

private theorem source_quadratic (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (sourceOnly : ∀i, i≠F.spine.node 0 → D2 A i=0) :
    rawDefect (ordinaryStep A g) (ordinaryShift A g) (1:Fin s→K) 1=
      (Pi.single (F.spine.node 0) (1:K)) := by
  unfold ordinaryStep ordinaryShift
  rw [normalized_defect ng,Frame.original_front_defect]
  funext i
  by_cases e : i=F.spine.node 0
  · rw [e,Pi.smul_apply,(forward_three F o lo ng hd).1,smul_eq_mul,inv_mul_cancel₀ (pow_ne_zero 2 ng),
      Pi.single_eq_same]
  · rw [Pi.smul_apply,sourceOnly i e,smul_eq_mul,mul_zero,Pi.single_eq_of_ne e]

omit [CharZero K] in
private theorem step_source (F : Frame A b g) (i : Fin s) :
    ordinaryStep A g (Pi.single (F.spine.node 0) (1:K) : Fin s→K) i= sourceColumn F i := by
  change g⁻¹*((edgeMatrix A g *ᵥ Pi.single (F.spine.node 0) (1:K)) i)=_
  rw [Matrix.mulVec_single_one]
  exact (div_eq_inv_mul _ _).symm

theorem forward_two_reads (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.t/g)=0) (sourceOnly : ∀i, i≠F.spine.node 0 → D2 A i=0) :
    let u:=F.t/g
    let a:=forwardCoefficients u
    let k:=feed u
    (∀i,forwardAccelerator F i=k*(quadraticMark a (ordinaryClock A g i)-(Pi.single (F.spine.node 0) (1:K) : Fin s→K) i)) ∧
    (∀i, i≠F.spine.node 0 → forwardFollower F i=k*
      (integratedStrictMark a (ordinaryClock A g i)-forwardEpsilon u*sourceColumn F i)) := by
  let n:=ordinaryStep A g
  let h:=ordinaryShift A g
  let u:=F.t/g
  let q : Fin s→K:=Pi.single (F.spine.node 0) (1:K)
  let a:=forwardCoefficients u
  let k:=feed u
  have site:=F.ends o lo ng hd
  have hu : u≠0 := div_ne_zero site.live_front ng
  have normalized:=F.original_front_laws o lo ng hd site
  have seed : n 1=h*1:=normalized_seed normalized
  have cubic : (2:K) • n (h*(h*1))=n (n (n 1))+h*n (n 1):=normalized_cube normalized
  have dq : rawDefect n h (1:Fin s→K) 1=q:=source_quadratic F o lo ng hd sourceOnly
  have es : ∀i,forwardAccelerator F i=k*(quadraticMark a (1+h i)-q i):=by
    intro i
    have e:=congrFun dq i
    have r:=congrFun seed i
    change n 1 i=h i*1 at r
    simp only [rawDefect,one_pow,one_smul,mul_one,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul,Pi.mul_apply,Pi.one_apply] at e
    have rs : rawSlope (1:K) u=slope u:=by simp [rawSlope,slope]
    have rf : rawFeed (1:K) u=feed u:=by simp [rawFeed,feed,rawBeta,beta]
    have scal:=forward_quadratic_mark hu clean (1+h i)
    change 2*(rawSlope 1 u*((h i-u*1)*n 1 i)-rawFeed 1 u*n (n 1) i)=
      feed u*(quadraticMark (forwardCoefficients u) (1+h i)-q i)
    rw [rs,rf,mul_one,r,mul_one]
    rw [mul_sub (feed u) (quadraticMark (forwardCoefficients u) (1+h i)) (q i),←scal]
    change _=((2*slope u*(1+u)-2*feed u)+(-2*slope u*(2+u)+4*feed u)*(1+h i)+
      (2*slope u-feed u)*(1+h i)^2)-feed u*q i
    linear_combination -(feed u)*e
  refine ⟨fun i=>by simpa only [ordinary_clock_shift ng] using es i,?_⟩
  intro i nei
  have vector : forwardAccelerator F=k • ((fun j=>quadraticMark a (1+h j))-q):=funext es
  have m:=quadratic_hop n h (1:Fin s→K) seed cubic a i
  dsimp only at m
  simp only [Pi.one_apply,mul_one,dq] at m
  change n (forwardAccelerator F) i=_
  rw [vector,map_smul,map_sub]
  change k*(n (fun j=>quadraticMark a (1+h j)) i-n q i)=_
  rw [m,step_source F i,ordinary_clock_shift ng]
  have zero : q i=0 := by
    change (Pi.single (F.spine.node 0) (1:K) : Fin s→K) i=0
    rw [Pi.single_eq_of_ne nei]
  rw [zero,mul_zero,add_zero]
  unfold forwardEpsilon
  change _=k*(integratedStrictMark a (1+h i)-(1-a 2/3)*sourceColumn F i)
  ring

omit [CharZero K] in
/-- True chronology, rather than any clock inequality, makes the
first strict follower vanish before zero-based level four. -/
theorem forward_follower_early (F : Frame A b g) (ng : g≠0) (h : F.Ends)
    {i : Fin 10} (lt : i.val<4) : forwardFollower F (F.spine.node i)=0 := by
  have adv : F.cover.Col 4 (FrontRead.hop A g F.frontHead):=by
    simpa only [FrontRead.hop,mat_apply,pow_one] using F.cover.col_power h.front 1
  have zero : FrontRead.hop A g F.frontHead (F.spine.node i)=0:=by
    by_contra nz
    have bad:=adv _ (F.alone i).1 nz
    rw [(F.alone i).2.1] at bad
    omega
  rw [actual_forward_follower F ng,Pi.smul_apply,zero,smul_zero]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
