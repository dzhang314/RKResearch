module
public import SDIRKSevenWordSupport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! # The particular actual degree-two words at the two physical ends -/
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch SDIRKSix
open scoped Matrix BigOperators

noncomputable section

variable {K : Type*} [Field K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8 → K} {γ : K}

def borderQuadratic (rear : Bool) (z u : K) : Op K :=
  let T := if rear then Op.Y z else Op.X z
  .mul (.sub T (.scale 1 .ident)) (.sub T (.scale (1+u) .ident))

/-- General two-coefficient degree-two lift; its four pairings can be
evaluated uniformly before substituting the arithmetic or zero phase. -/
def borderLift (rear : Bool) (z u p q : K) : Op K :=
  .sub (.scale p (Op.J2 z)) (.scale (-q) (borderQuadratic rear z u))

def liftCoefficients (u : K) (arith : Bool) : K × K :=
  if arith then (-arithmeticD u,3*u-2) else (1,0)

def phaseLift (rear arith : Bool) (z u : K) : Op K :=
  borderLift rear z u (liftCoefficients u arith).1 (liftCoefficients u arith).2

lemma height_borderLift (rear : Bool) (z u p q : K) :
    Op.height (borderLift rear z u p q)=2 := by cases rear <;> rfl

lemma height_phaseLift (rear arith : Bool) (z u : K) :
    Op.height (phaseLift rear arith z u)=2 := height_borderLift rear z u _ _

/-- Raw zero taps remain valid guards even on masks with a zero third rear
weight. A nonzero rear tap is used only with its literal live denominator. -/
def FrontTapGuard (γ : K) (A : Matrix (Fin 8) (Fin 8) K) : Bool → Prop
  | false => A 2 1=0
  | true => frontNearTap γ A≠0

def RearTapGuard (γ : K) (A : Matrix (Fin 8) (Fin 8) K) (b : Fin 8 → K) : Bool → Prop
  | false => A 6 5=0
  | true => b 5≠0 ∧ rearNearTap γ A b≠0

private lemma first_three {i : Fin 8} (hi : i.val<3) : i=0 ∨ i=1 ∨ i=2 := by
  have h : i.val=0 ∨ i.val=1 ∨ i.val=2 := by omega
  rcases h with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

private lemma last_three {i : Fin 8} (hi : 5 ≤ i.val) : i=5 ∨ i=6 ∨ i=7 := by
  have h : i.val=5 ∨ i.val=6 ∨ i.val=7 := by have := i.isLt; omega
  rcases h with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

private lemma frontN₀ (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (f : Fin 8 → K) : Op.eval A (Op.N γ⁻¹) f 0=0 := by
  rw [Op.eval_N_at,head₀ ha hd]
  linear_combination (f 0)*(inv_mul_cancel₀ hγ)

private lemma frontN₁ (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (f : Fin 8 → K) : Op.eval A (Op.N γ⁻¹) f 1=γ⁻¹*A 1 0*f 0 := by
  rw [Op.eval_N_at,head₁ ha hd]
  linear_combination (f 1)*(inv_mul_cancel₀ hγ)

private lemma frontN₂ (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (f : Fin 8 → K) : Op.eval A (Op.N γ⁻¹) f 2=γ⁻¹*A 2 0*f 0+γ⁻¹*A 2 1*f 1 := by
  rw [Op.eval_N_at,front_head₂ ha hd]
  linear_combination (f 2)*(inv_mul_cancel₀ hγ)

private lemma rearN₇ (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (f : Fin 8 → K) : Op.evalAdj A (Op.N γ⁻¹) f 7=0 := by
  rw [Op.evalAdj_N_at,adjoint_at_last ha hd]
  linear_combination (f 7)*(inv_mul_cancel₀ hγ)

private lemma rearN₆ (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (f : Fin 8 → K) : Op.evalAdj A (Op.N γ⁻¹) f 6=γ⁻¹*A 7 6*f 7 := by
  rw [Op.evalAdj_N_at,adjoint_at_penultimate ha hd]
  linear_combination (f 6)*(inv_mul_cancel₀ hγ)

private lemma rearN₅ (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (f : Fin 8 → K) : Op.evalAdj A (Op.N γ⁻¹) f 5=γ⁻¹*A 6 5*f 6+γ⁻¹*A 7 5*f 7 := by
  rw [Op.evalAdj_N_at,adjoint_at_third_last ha hd]
  linear_combination (f 5)*(inv_mul_cancel₀ hγ)

lemma frontJ2_reads (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0) :
    Op.eval A (Op.J2 γ⁻¹) 1 0=0 ∧ Op.eval A (Op.J2 γ⁻¹) 1 1=0 ∧
      Op.eval A (Op.J2 γ⁻¹) 1 2=(γ⁻¹*A 2 1)*(γ⁻¹*A 1 0) := by
  let f : Fin 8 → K := Op.eval A (Op.N γ⁻¹) 1
  change Op.eval A (Op.N γ⁻¹) f 0=0 ∧ Op.eval A (Op.N γ⁻¹) f 1=0 ∧
    Op.eval A (Op.N γ⁻¹) f 2=(γ⁻¹*A 2 1)*(γ⁻¹*A 1 0)
  have z : f 0=0 := frontN₀ ha hd hγ 1
  have p : f 1=γ⁻¹*A 1 0 := by
    change Op.eval A (Op.N γ⁻¹) 1 1=_
    rw [frontN₁ ha hd hγ,Pi.one_apply,mul_one]
  refine ⟨frontN₀ ha hd hγ f,?_,?_⟩
  · rw [frontN₁ ha hd hγ,z,mul_zero]
  · rw [frontN₂ ha hd hγ,z,p,mul_zero,zero_add]

lemma rearJ2_reads (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0) :
    Op.evalAdj A (Op.J2 γ⁻¹) b 7=0 ∧ Op.evalAdj A (Op.J2 γ⁻¹) b 6=0 ∧
      Op.evalAdj A (Op.J2 γ⁻¹) b 5=(γ⁻¹)^2*A 6 5*(A 7 6*b 7) := by
  let f := Op.evalAdj A (Op.N γ⁻¹) b
  change Op.evalAdj A (Op.N γ⁻¹) f 7=0 ∧ Op.evalAdj A (Op.N γ⁻¹) f 6=0 ∧
    Op.evalAdj A (Op.N γ⁻¹) f 5=(γ⁻¹)^2*A 6 5*(A 7 6*b 7)
  have z : f 7=0 := rearN₇ ha hd hγ b
  have p : f 6=γ⁻¹*A 7 6*b 7 := rearN₆ ha hd hγ b
  refine ⟨rearN₇ ha hd hγ f,?_,?_⟩
  · rw [rearN₆ ha hd hγ,z,mul_zero]
  · rw [rearN₅ ha hd hγ,z,p,mul_zero,add_zero]
    ring

private lemma evalAdj_rear_shift (z a : K) (f : Fin 8 → K) (i : Fin 8) :
    Op.evalAdj A (.sub (Op.Y z) (.scale a .ident)) f i=
      (z*reflectedClock A i-a)*f i := by
  change z*f i-z*(nodes A i*f i)-a*f i=(z*(1-nodes A i)-a)*f i
  ring

lemma front_lift_apply (z u p q : K) (i : Fin 8) :
    Op.eval A (borderLift false z u p q) 1 i =
      p*Op.eval A (Op.J2 z) 1 i+q*((clock z A i-1)*(clock z A i-(1+u))) := by
  change p*Op.eval A (Op.J2 z) 1 i-(-q)*
    Op.eval A (.sub (Op.X z) (.scale 1 .ident))
      (Op.eval A (.sub (Op.X z) (.scale (1+u) .ident)) 1) i=_
  rw [eval_clock_shift,eval_clock_shift,Pi.one_apply,mul_one]
  ring

lemma rear_lift_apply (z u p q : K) (i : Fin 8) :
    Op.evalAdj A (borderLift true z u p q) b i =
      p*Op.evalAdj A (Op.J2 z) b i+
        q*((z*reflectedClock A i-1)*(z*reflectedClock A i-(1+u)))*b i := by
  change p*Op.evalAdj A (Op.J2 z) b i-(-q)*
    Op.evalAdj A (.sub (Op.Y z) (.scale (1+u) .ident))
      (Op.evalAdj A (.sub (Op.Y z) (.scale 1 .ident)) b) i=_
  rw [evalAdj_rear_shift,evalAdj_rear_shift]
  ring

theorem actual_front_lift_clears (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (af : Bool) (guard : FrontTapGuard γ A af) :
    clearsFront 3 (Op.eval A (phaseLift false af γ⁻¹ (frontFirstGap γ A)) 1) := by
  let u := frontFirstGap γ A
  let r := frontNearTap γ A
  obtain ⟨j0,j1,j2⟩ := frontJ2_reads ha hd hγ
  have z10 : γ⁻¹*A 1 0=u := (div_eq_inv_mul _ _).symm
  have z21 : γ⁻¹*A 2 1=r := (div_eq_inv_mul _ _).symm
  cases af
  · change A 2 1=0 at guard
    rw [guard,mul_zero,zero_mul] at j2
    intro i hi
    change Op.eval A (borderLift false γ⁻¹ u 1 0) 1 i=0
    rw [front_lift_apply,one_mul,zero_mul,add_zero]
    rcases first_three hi with e | e | e
    · exact e ▸ j0
    · exact e ▸ j1
    · exact e ▸ j2
  · change r≠0 at guard
    have ar := (actual_front_phase ho ha hd hγ).resolve_left (fun x => guard x.tapZero)
    rw [z10,z21] at j2
    have c2 : clock γ⁻¹ A 2=1+2*u := (front_bank_clock₂ hγ).trans (by rw [ar.third])
    intro i hi
    change Op.eval A (borderLift false γ⁻¹ u (-arithmeticD u) (3*u-2)) 1 i=0
    rw [front_lift_apply]
    rcases first_three hi with e | e | e
    · rw [e,j0,front_bank_clock₀ ha hd hγ,sub_self]
      ring
    · rw [e,j1,front_bank_clock₁ ha hd hγ]
      change -arithmeticD u*0+(3*u-2)*((1+u-1)*(1+u-(1+u)))=0
      ring
    · rw [e,j2,c2]
      linear_combination (-u)*ar.read.tapLaw

theorem actual_rear_lift_clears (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (ar : Bool) (guard : RearTapGuard γ A b ar) :
    clearsRear 5 (Op.evalAdj A (phaseLift true ar γ⁻¹ (rearFirstGap γ A)) b) := by
  let v := rearFirstGap γ A
  let r := rearNearTap γ A b
  obtain ⟨j7,j6,j5⟩ := rearJ2_reads (b:=b) ha hd hγ
  cases ar
  · change A 6 5=0 at guard
    rw [guard,mul_zero,zero_mul] at j5
    intro i hi
    change Op.evalAdj A (borderLift true γ⁻¹ v 1 0) b i=0
    rw [rear_lift_apply,one_mul,zero_mul,zero_mul,add_zero]
    rcases last_three hi with e | e | e
    · exact e ▸ j5
    · exact e ▸ j6
    · exact e ▸ j7
  · change b 5≠0 ∧ r≠0 at guard
    obtain ⟨b5,hr⟩ := guard
    have ar := (actual_rear_phase ho ha hd hγ b5).resolve_left (fun x => hr x.tapZero)
    have link : A 7 6*b 7=γ*b 6*v := (actual_rear_local_reads ho ha hd hγ b5).terminalTap
    have h65 : A 6 5*b 6=(γ*b 5)*r := by
      change A 6 5*b 6=(γ*b 5)*(A 6 5*b 6/(γ*b 5))
      field_simp [hγ,b5]
    have cross : Op.evalAdj A (Op.J2 γ⁻¹) b 5=b 5*r*v := by
      rw [j5,link]
      calc
        _ = (γ⁻¹)^2*γ*(A 6 5*b 6)*v := by ring
        _ = (γ⁻¹*γ)^2*b 5*r*v := by rw [h65]; ring
        _ = _ := by rw [inv_mul_cancel₀ hγ,one_pow,one_mul]
    have y5 : γ⁻¹*reflectedClock A 5=1+2*v := (rear_bank_clock₂ ho ha hd hγ).trans
      (by rw [ar.third])
    intro i hi
    change Op.evalAdj A (borderLift true γ⁻¹ v (-arithmeticD v) (3*v-2)) b i=0
    rw [rear_lift_apply]
    rcases last_three hi with e | e | e
    · rw [e,cross,y5]
      linear_combination (-(b 5)*v)*ar.read.tapLaw
    · rw [e,j6,rear_bank_clock₁ ho ha hd hγ]
      change -arithmeticD v*0+(3*v-2)*((1+v-1)*(1+v-(1+v)))*b 6=0
      ring
    · rw [e,j7,rear_bank_clock₀ ho ha hd hγ,sub_self]
      ring

/-- Four actual ordinary grade-six word contacts, valid for any true
pair of tap phases. No ordinary order of the reverse is used. -/
theorem actual_crossing_expectations (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) (af ar : Bool)
    (hf : FrontTapGuard γ A af) (hr : RearTapGuard γ A b ar) (mf mr : Bool) :
    Op.expectation (crossingWord γ⁻¹ (clock γ⁻¹ A 3) (clock γ⁻¹ A 4)
      (phaseLift false af γ⁻¹ (frontFirstGap γ A)) (phaseLift true ar γ⁻¹ (rearFirstGap γ A))
      mf mr)=0 :=
  actual_four_supported_expectations ho ha hd hγ _ _
    (le_of_eq (height_phaseLift false af γ⁻¹ _)) (le_of_eq (height_phaseLift true ar γ⁻¹ _))
    (actual_front_lift_clears ho ha hd hγ af hf) (actual_rear_lift_clears ho ha hd hγ ar hr) mf mr

#print axioms actual_front_lift_clears
#print axioms actual_rear_lift_clears
#print axioms actual_crossing_expectations

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
