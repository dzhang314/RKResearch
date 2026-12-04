module

public import RKCert.ReviewedNative.SDIRK8MiddleMidpointPlacements
public import RKCert.ReviewedNative.SDIRK8PositiveActualAccelerator
public import RKCert.ReviewedNative.SDIRK8PositiveOppositeFifthCross
public import RKCert.ReviewedNative.SDIRK8PositiveSameSideMidpointWords
public import RKCert.ReviewedNative.SDIRK8PositiveSameSideMidpointArithmetic
public import RKCert.ReviewedNative.SDIRK8EqualOpeningParityActual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Accelerator
open RKResearch CubicReads FrontRead RearRead ShiftedWords ShiftedWords.Mirror
open Interpolation LocalCubic DelayedRatio RegularClock.FrontClock
open DepthEight.Accelerated DepthEight.ShortFace

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem actual_positive_repeated_excluded (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (dirty : ∀i,monomialStageDefect A 1 i≠0) (shared : F.u/g=F.t/g)
    (D0 : Split337.carrier g (F.t/g)=0) (f : Fit F) (signOne : f.lam=1) : False := by
  classical
  let u := F.t/g
  let c (i : Fin 10) := nodes A (F.spine.node i)
  let z (i : Fin 10) := normalizedDefect A g (F.spine.node i)
  let m : K := ((1/2:K)-g)/g
  let e := F.ends o lo ng hd
  have same : F.t=F.u := calc
    F.t=(F.t/g)*g := (div_mul_cancel₀ _ ng).symm
    _=(F.u/g)*g := congrArg (fun x : K => x*g) shared.symm
    _=F.u := div_mul_cancel₀ _ ng
  have tEq : F.t=g*u := by dsimp only [u];field_simp
  have midEq : g*m=1/2-g := by dsimp only [m];field_simp
  have unit (i) : b i*D2 A i=signedSecond A b i := by
    simpa only [signOne,one_mul] using f.signed i
  have weights := normalized_output_weights_ne o F.width.le lo ng hd dirty
  have guards := actual_front_opening_guards F o lo ng hd dirty
  have notMid := (actual_midpoints_equal_shift_scale_one F o lo ng hd dirty same unit).2
  obtain ⟨M,deck⟩ := actual_midpoint_deck F o lo ng hd dirty same unit
  have reads := actual_accelerator_reads F o lo ng hd same unit
  obtain ⟨fzero,rzero,fstep,rstep⟩ := actual_action_zero_and_progress F e ng guards.beta weights reads
  have leftEq (i : Fin 10) : leftShift F i=(c i-g)/g := by simp [leftShift,shift,c]
  have rightEq (i : Fin 10) : rightShift F i=(1-g-c (Frame.back i))/g := rfl
  have leftMid (i : Fin 10) (h : c i=1/2) : leftShift F i=m := by rw [leftEq,h]
  have rightMid (i : Fin 10) (h : c (Frame.back i)=1/2) : rightShift F i=m := by
    rw [rightEq,h]
    congr 1
    ring
  have nodesOff (j : Fin 3) : m-(j.val:K)*u≠0 := by
    intro root
    have r := sub_eq_zero.mp root
    have clocks := (original_clocks F o lo ng hd e j).1
    change c (outerOpening j)=g+(j.val:K)*(g*u) at clocks
    apply (notMid j).1
    change c (outerOpening j)=1/2
    linear_combination clocks-g*r+midEq
  have off₀ : m≠0 := by simpa only [Fin.val_zero,Nat.cast_zero,zero_mul,sub_zero] using nodesOff 0
  have off₁ : m-u≠0 := by simpa only [Fin.val_one,Nat.cast_one,one_mul] using nodesOff 1
  have off₂ : m-2*u≠0 := by
    have two : ((2:Fin 3).val:K)=2 := by norm_num
    simpa only [two] using nodesOff 2
  have liveD (x y : K) (ne : x≠y) :
      head u m x*action u m y-head u m y*action u m x≠0 := by
    rw [fixed_clock_determinant]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num : (-4:K)≠0) (pow_ne_zero 3 guards.u0)) guards.u2)
      (pow_ne_zero 2 guards.u1)) off₀) off₁) off₂) (sub_ne_zero.mpr ne.symm)
  have liveHead (x : K) (h : action u m x=0) : head u m x≠0 := by
    intro no
    have different : x≠x+1 := by
      intro eq
      have bad : (1:K)=0 := by linear_combination -eq
      exact one_ne_zero bad
    have det := liveD x (x+1) different
    exact det (by rw [no,h,zero_mul,mul_zero,sub_self])
  have distinct_mid {i j : Fin 10} (ij : i≠j) (hi : c i=1/2) (hj : c j=1/2) : z i≠z j :=
    fun eq => ij (deck.injective (Prod.ext (hi.trans hj.symm) eq))
  have reflects (i j : Fin 4) (hi : i∉M) (hj : j∉M)
      (others : ∀k : Fin 4,k≠i → k≠j → k∈M) :
      c (middleSlot i)+c (middleSlot j)=1 ∧ z (middleSlot i)=z (middleSlot j) :=
    two_remaining_middle_reflect c z deck.injective deck.reflected deck.outerReflected i j
      (fun h=>hi ((deck.atMid i).mpr h)) (fun k ki kj=>(deck.atMid k).mp (others k ki kj))
  have front_same (p : c 3=1/2) (q : c 4=1/2) (cc : c 5+c 6=1) : False := by
    obtain ⟨a,bc⟩ := front_same_side_words F o e p q cc
    rw [←same,tEq] at a bc
    exact no_centered_pair_on_repeated ng D0 a bc
  have rear_same (p : c 6=1/2) (q : c 5=1/2) (cc : c 3+c 4=1) : False := by
    obtain ⟨a,bc⟩ := rear_same_side_words F o e p q cc
    rw [←same,tEq] at a bc
    have mref : 1-(1/2:K)=1/2 := by norm_num
    have h₁ := trace_reversed g (g*u) (g*u) [.mark (1/2),.hop g,.hop g]
    have h₂ := trace_reversed g (g*u) (g*u) [.mark (1/2),.mark (1/2),.hop g]
    simp only [sign,reverse,List.nil_append,List.cons_append,mref,neg_one_mul,a,neg_zero] at h₁
    simp only [sign,reverse,List.nil_append,List.cons_append,mref,neg_neg,one_mul] at h₂
    exact no_centered_pair_on_repeated ng D0 h₁ (by rwa [h₂])
  have both_fourths (p : c 3=1/2) (q : c 6=1/2) : False := by
    have a : action u m (z 3)=0 := by
      have b := fzero
      change action u (leftShift F 3) (z 3)=0 at b
      rwa [leftMid 3 p] at b
    have b : action u m (z 6)=0 := by
      have h := rzero
      change action u (rightShift F 3) (z 6)=0 at h
      rwa [rightMid 3 q] at h
    exact liveD _ _ (distinct_mid (by decide : (3:Fin 10)≠6) p q)
      (by rw [a,b,mul_zero,mul_zero,sub_self])
  have mixed_left (p : c 3=1/2) (cc : c 4+c 6=1) (zz : z 4=z 6) : False := by
    have a : action u m (z 3)=0 := by
      have q := fzero
      change action u (leftShift F 3) (z 3)=0 at q
      rwa [leftMid 3 p] at q
    have start : head u (leftShift F 3) (z 3)≠0 := by rw [leftMid 3 p]; exact liveHead _ a
    have active := fstep start
    have loc : leftShift F 4=rightShift F 3 := by
      rw [leftEq,rightEq]
      change (c 4-g)/g=(1-g-c 6)/g
      congr 1
      linear_combination cc
    apply active
    change action u (leftShift F 4) (z 4)=0
    rw [loc,zz]
    exact rzero
  have mixed_right (p : c 6=1/2) (cc : c 3+c 5=1) (zz : z 3=z 5) : False := by
    have a : action u m (z 6)=0 := by
      have q := rzero
      change action u (rightShift F 3) (z 6)=0 at q
      rwa [rightMid 3 p] at q
    have start : head u (rightShift F 3) (z 6)≠0 := by rw [rightMid 3 p]; exact liveHead _ a
    have active := rstep start
    have loc : rightShift F 4=leftShift F 3 := by
      rw [leftEq,rightEq]
      change (1-g-c 5)/g=(c 3-g)/g
      congr 1
      linear_combination -cc
    apply active
    change action u (rightShift F 4) (z 5)=0
    rw [loc,←zz]
    exact fzero
  have both_fifths (p : c 4=1/2) (q : c 5=1/2) (cc : c 3+c 6=1) (away : c 3≠1/2) : False := by
    have raw := opposite_fifth_cross F o e same cc away p q
    obtain ⟨rH,rG⟩ := reads.rear 4
    obtain ⟨lH,lG⟩ := reads.front 4
    rw [rightMid 4 q] at rH rG
    rw [leftMid 4 p] at lH lG
    let w := b (F.spine.node 5)
    change 2*F.rearHead (F.spine.node 5)=g^5*w*head u m (z 5) at rH
    change 12*beta u*reverseStep A g F.rearHead (F.spine.node 5)=g^6*w*action u m (z 5) at rG
    change 2*F.frontHead (F.spine.node 4)=g^5*head u m (z 4) at lH
    change 12*beta u*hop A g F.frontHead (F.spine.node 4)=g^6*action u m (z 4) at lG
    have product :
        (g^6*w*action u m (z 5))*(g^5*head u m (z 4))-
          (g^5*w*head u m (z 5))*(g^6*action u m (z 4))=0 := by
      rw [←rG,←lH,←rH,←lG]
      linear_combination 24*beta u*raw
    have x : (g^11*w)*(head u m (z 4)*action u m (z 5)-head u m (z 5)*action u m (z 4))=0 := by
      linear_combination product
    exact liveD _ _ (distinct_mid (by decide : (4:Fin 10)≠5) p q)
      ((mul_eq_zero.mp x).resolve_left (mul_ne_zero (pow_ne_zero _ ng) (weights _)))
  have present (i : Fin 4) (h : i∈M) : c (middleSlot i)=1/2 := (deck.atMid i).mp h
  rcases midpoint_choices M deck.count with h|h|h|h|h|h
  · have adj := reflects 2 3 (by rw [h];decide) (by rw [h];decide)
      (by rw [h];decide)
    exact front_same (present 0 (by rw [h]; decide)) (present 1 (by rw [h]; decide)) adj.1
  · have adj := reflects 1 3 (by rw [h];decide) (by rw [h];decide)
      (by rw [h];decide)
    exact mixed_left (present 0 (by rw [h]; decide)) adj.1 adj.2
  · exact both_fourths (present 0 (by rw [h]; decide)) (present 3 (by rw [h]; decide))
  · have adj := reflects 0 3 (by rw [h];decide) (by rw [h];decide)
      (by rw [h];decide)
    exact both_fifths (present 1 (by rw [h]; decide)) (present 2 (by rw [h]; decide)) adj.1
      (fun eq=> (show (0:Fin 4)∉M by rw [h];decide) ((deck.atMid 0).mpr eq))
  · have adj := reflects 0 2 (by rw [h];decide) (by rw [h];decide)
      (by rw [h];decide)
    exact mixed_right (present 3 (by rw [h]; decide)) adj.1 adj.2
  · have adj := reflects 0 1 (by rw [h];decide) (by rw [h];decide)
      (by rw [h];decide)
    exact rear_same (present 3 (by rw [h]; decide)) (present 2 (by rw [h]; decide)) adj.1

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Accelerator
