module
public import SDIRKSevenHiddenSimpleData
public import SDIRKSevenSimpleGhostSound
public import SDIRKSevenDoubleCubicPure
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open TowerVector RKResearch.Certified.Graded.SDIRKSeven.Border

noncomputable section
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [CharZero K]
local instance : Arithmetic K := ringArith K
local instance : Arithmetic Int := coeffIntArith
local instance : Arithmetic HiddenAlpha := hiddenAlphaArith
local instance : Arithmetic HiddenBeta := hiddenBetaArith
local instance (A : Type*) [Arithmetic A] : Arithmetic (List A) := listArith A

section Scalar
variable {A : Type*} [Arithmetic A] (f : ProgramMap A K)

theorem hiddenALeader_read (a : A) :
    f.f (hiddenALeader a)=f.f a^2-8*f.f a-8 := by
  simp [hiddenALeader,subR,ProgramMap.add,ProgramMap.mul,ProgramMap.neg,ProgramMap.power,native_num,native_pow]
  ring

theorem hiddenC0_read (a : A) : f.f (hiddenC0 a)=-6*f.f a^2+42*f.f a+48 := by
  simp [hiddenC0,ProgramMap.add,ProgramMap.mul,ProgramMap.neg,ProgramMap.power,native_num,native_pow]

theorem hiddenD0_read (a : A) : f.f (hiddenD0 a)=3*f.f a^2-18*f.f a-24 := by
  simp [hiddenD0,subR,ProgramMap.add,ProgramMap.mul,ProgramMap.neg,ProgramMap.power,native_num,native_pow]
  ring

/-- Both equalities are denominator-cleared; there is no requirement
that the leading coefficient of the physical quadratic is nonzero. -/
theorem hidden_actual_tower_relations {u a : K}
    (h : pureThirdPolynomial u=0) (q : pureFourthPolynomial u a=0) :
    let α := 4*u
    let A := α^2-8*α-8
    let C := -6*α^2+42*α+48
    let D := 3*α^2-18*α-24
    let β := A*a
    (α^3-12*α^2+12*α+32=0) ∧ (β^2+C*β+A*D=0) := by
  dsimp
  unfold pureThirdPolynomial at h
  unfold pureFourthPolynomial at q
  constructor
  · linear_combination (16:K)*h
  · linear_combination (8*((4*u)^2-8*(4*u)-8))*q

theorem hiddenSimpleCombination_no_common {rear : Bool} {z a b v q c : A} {n : Int}
    (h : f.f (hiddenSimpleCombination rear z a b v q c n)=0) (hn : n≠0)
    (hq : causalQ (f.f z) (arithmeticCoeffs (f.f a/4)) (simpleRearCoeffs rear (f.f v))=0)
    (hc : ((f.f a)^2-8*f.f a-8)*f.f z*
      causalL (f.f z) (arithmeticCoeffs (f.f a/4)) (simpleRearCoeffs rear (f.f v))-
      f.f b*causalT (f.f z) (arithmeticCoeffs (f.f a/4)) (simpleRearCoeffs rear (f.f v))=0) : False := by
  let H := ghostBank true a
  let B : Fin 3→A := if rear then simpleGBank v else simpleZBank
  let U := arithmeticCoeffs (f.f a/4)
  let V := simpleRearCoeffs rear (f.f v)
  have F (i : Fin 3) : f.f (H i)=128*U i := ghostBank_read f true a i
  have R (i : Fin 3) : f.f (B i)=2*V i := simpleRearBank_read f rear v i
  have qr : f.f (ghostPairTapeQ z H B)=0 := by
    rw [ghostPairTapeQ_read f z H B 128 2 U V F R,hq,mul_zero]
  have BR (i : Fin 4) : f.f (ghostAdvance B i)=12*causalAdvance V i := by
    rw [ghostAdvance_read f]
    simp_rw [R,causalAdvance_scale]
    ring
  have base (j : Nat) (hj : j<3) : f.f (ghostBeta z H (ghostAdvance B) j)=
      5040*(128*12)*betaCross (f.f z) U (causalAdvance V) j := by
    rw [ghostBeta_read f (by decide) (by decide) _ _ _ _ hj]
    simp_rw [F,BR,betaCross_scale]
    ring
  have cr : f.f (hiddenSimpleC1 z a b H B)=0 := by
    simp only [hiddenSimpleC1,subR,ProgramMap.add,ProgramMap.mul,ProgramMap.neg,
      hiddenALeader_read,base 0 (by decide),base 1 (by decide)]
    change _*((_)*causalL (f.f z) U V) + -(_*((_) * causalT (f.f z) U V))=0
    linear_combination (5040*(128*12):K)*hc
  change f.f (q*ghostPairTapeQ z H B+c*hiddenSimpleC1 z a b H B ⊖ (n:A))=0 at h
  simp only [subR,ProgramMap.add,ProgramMap.mul,ProgramMap.neg,ProgramMap.int,qr,cr,
    mul_zero,zero_add,neg_eq_zero] at h
  exact (Int.cast_ne_zero.mpr hn) h
end Scalar

def hiddenARead (a : K) (ha : a^3-12*a^2+12*a+32=0) : ProgramMap HiddenAlpha K :=
  vectorRead (coeffIntMap K) a (·==0) (fun i hi=>by rw [beq_iff_eq.mp hi]; exact Int.cast_zero)
    hiddenAlphaRel (by
      change ure (fun n : Int=>(n:K)) a [-32,-12,12]=a^3
      norm_num [ure]
      linear_combination -ha)

theorem hiddenARead_zero (a : K) (ha : a^3-12*a^2+12*a+32=0)
    (x : HiddenAlpha) (e : hiddenAlphaZero x=true) : (hiddenARead a ha).f x=0 := by
  change coeffEval (fun n : Int=>(n:K)) a x.val=0
  exact coeffEval_of_zero _ _ _ _ e (fun n hn=>by rw [beq_iff_eq.mp hn,Int.cast_zero])

theorem hiddenARead_root (a : K) (ha : a^3-12*a^2+12*a+32=0) :
    (hiddenARead a ha).f hiddenAlphaRoot=a := by
  change ure (fun n : Int=>(n:K)) a [0,1]=a
  simp [ure]

def HiddenQuadratic (a b : K) : Prop :=
  b^2+(-6*a^2+42*a+48)*b+(a^2-8*a-8)*(3*a^2-18*a-24)=0

def hiddenBRead (a b : K) (ha : a^3-12*a^2+12*a+32=0)
    (hb : HiddenQuadratic a b) : ProgramMap HiddenBeta K :=
  vectorRead (hiddenARead a ha) b hiddenAlphaZero (hiddenARead_zero a ha) hiddenBetaRel (by
    change ure (hiddenARead a ha).f b
      [-(hiddenALeader hiddenAlphaRoot*hiddenD0 hiddenAlphaRoot),-hiddenC0 hiddenAlphaRoot]=b^2
    simp only [ure_cons,ProgramMap.mul,ProgramMap.neg,hiddenALeader_read,hiddenC0_read,
      hiddenD0_read,hiddenARead_root]
    unfold HiddenQuadratic at hb
    simp [ure]
    linear_combination -hb)

theorem hiddenBRead_zero (a b : K) (ha : a^3-12*a^2+12*a+32=0) (hb : HiddenQuadratic a b)
    (x : HiddenBeta) (e : hiddenBetaZero x=true) : (hiddenBRead a b ha hb).f x=0 := by
  change coeffEval (hiddenARead a ha).f b x.val=0
  exact coeffEval_of_zero _ _ _ _ e (hiddenARead_zero a ha)

theorem hiddenBRead_root (a b : K) (ha : a^3-12*a^2+12*a+32=0) (hb : HiddenQuadratic a b) :
    (hiddenBRead a b ha hb).f hiddenBetaRoot=b := by
  change ure (hiddenARead a ha).f b [numR 0,numR 1]=b
  simp [ure,ProgramMap.num,native_num]

theorem hiddenBRead_a (a b : K) (ha : a^3-12*a^2+12*a+32=0) (hb : HiddenQuadratic a b) :
    (hiddenBRead a b ha hb).f (gConst hiddenAlphaRoot)=a := by
  change ure (hiddenARead a ha).f b [hiddenAlphaRoot]=a
  simp [ure,hiddenARead_root]

def hiddenORead (r : Bool) (a b v : K) (ha : a^3-12*a^2+12*a+32=0) (hb : HiddenQuadratic a b)
    (hv : simpleRearRelation r v) :
    @ProgramMap HiddenOmega K (hiddenOmegaArith r) (ringArith K) :=
  vectorRead (hiddenBRead a b ha hb) v hiddenBetaZero (hiddenBRead_zero a b ha hb) (hiddenOmegaRel r) (by
    cases r
    · change v=0 at hv
      change ure (hiddenBRead a b ha hb).f v []=v^3
      simp [ure,hv]
    · change rearGhostCubic v=0 at hv
      change ure (hiddenBRead a b ha hb).f v [((-2:Int):HiddenBeta),numR 1,numR 4]=v^3
      simp only [ure_cons,ProgramMap.int,ProgramMap.num,native_num]
      norm_num [ure]
      unfold rearGhostCubic at hv
      linear_combination -hv)

def hiddenOReadAt (r : Bool) (a b v : K) (ha : a^3-12*a^2+12*a+32=0) (hb : HiddenQuadratic a b)
    (hv : simpleRearRelation r v) : HiddenOmega→K :=
  @ProgramMap.f HiddenOmega K (hiddenOmegaArith r) (ringArith K) (hiddenORead r a b v ha hb hv)

theorem hiddenORead_zero (r : Bool) (a b v : K) (ha : a^3-12*a^2+12*a+32=0) (hb : HiddenQuadratic a b)
    (hv : simpleRearRelation r v) (x : HiddenOmega) (e : hiddenOmegaZero x=true) :
    hiddenOReadAt r a b v ha hb hv x=0 := by
  change coeffEval (hiddenBRead a b ha hb).f v x.val=0
  exact coeffEval_of_zero _ _ _ _ e (hiddenBRead_zero a b ha hb)

theorem hiddenORead_inputs (r : Bool) (a b v : K) (ha : a^3-12*a^2+12*a+32=0) (hb : HiddenQuadratic a b)
    (hv : simpleRearRelation r v) :
    hiddenOReadAt r a b v ha hb hv (gConst (gConst hiddenAlphaRoot))=a ∧
    hiddenOReadAt r a b v ha hb hv (gConst hiddenBetaRoot)=b ∧
    hiddenOReadAt r a b v ha hb hv hiddenOmegaRoot=v := by
  constructor
  · change ure (hiddenBRead a b ha hb).f v [gConst hiddenAlphaRoot]=a
    simp [ure,hiddenBRead_a]
  constructor
  · change ure (hiddenBRead a b ha hb).f v [hiddenBetaRoot]=b
    simp [ure,hiddenBRead_root]
  · change ure (hiddenBRead a b ha hb).f v [numR 0,numR 1]=v
    simp [ure,ProgramMap.num,native_num]

/-- Exact whole-quotient certificate for the literal fourth-clock contact,
without any inversion or nonzero requirement on its center T. -/
theorem no_hidden_simple_contact {rear : Bool} {u a z v : K} {t : HiddenSimpleExact}
    (receipt : hiddenSimplePassed rear t=true) (hn : t.norm≠0)
    (hu : pureThirdPolynomial u=0) (ha : pureFourthPolynomial u a=0) (hv : simpleRearRelation rear v)
    (q : causalQ z (arithmeticCoeffs u) (simpleRearCoeffs rear v)=0)
    (l : z*causalL z (arithmeticCoeffs u) (simpleRearCoeffs rear v)=
      a*causalT z (arithmeticCoeffs u) (simpleRearCoeffs rear v)) : False := by
  let A := 4*u
  let B := (A^2-8*A-8)*a
  obtain ⟨hA,hB⟩ := hidden_actual_tower_relations hu ha
  change A^3-12*A^2+12*A+32=0 at hA
  change HiddenQuadratic A B at hB
  letI : Arithmetic HiddenOmega := hiddenOmegaArith rear
  let f := hiddenORead rear A B v hA hB hv
  let g := coeffListMap f z
  have e : g.f (hiddenSimpleDifference rear t)=0 :=
    coeffEval_of_zero f.f z _ _ receipt (hiddenORead_zero rear A B v hA hB hv)
  let a0 : List HiddenOmega := [gConst (gConst hiddenAlphaRoot)]
  let b0 : List HiddenOmega := [gConst hiddenBetaRoot]
  let v0 : List HiddenOmega := [hiddenOmegaRoot]
  let z0 : List HiddenOmega := [numR 0,numR 1]
  change g.f (hiddenSimpleCombination rear z0 a0 b0 v0
    (t.qWeight.map hiddenOmegaLoad) (t.cWeight.map hiddenOmegaLoad) t.norm)=0 at e
  obtain ⟨ra,rb,rv⟩ := hiddenORead_inputs rear A B v hA hB hv
  have za : g.f a0=A := (ghostListRead_const f z _).trans ra
  have zb : g.f b0=B := (ghostListRead_const f z _).trans rb
  have zv : g.f v0=v := (ghostListRead_const f z _).trans rv
  have zz : g.f z0=z := ghostListRead_root f z
  have gap : A/4=u := by dsimp [A]; ring
  refine hiddenSimpleCombination_no_common g e hn ?_ ?_
  · simpa only [za,zz,zv,gap] using q
  · rw [zz,zv,za,zb,gap]
    change (A^2-8*A-8)*z*causalL z (arithmeticCoeffs u) (simpleRearCoeffs rear v)-
      ((A^2-8*A-8)*a)*causalT z (arithmeticCoeffs u) (simpleRearCoeffs rear v)=0
    linear_combination (A^2-8*A-8)*l

structure HiddenSimpleReplays : Prop where
  zeroRear : hiddenSimplePassed false hiddenSimpleExactZ=true
  ghostRear : hiddenSimplePassed true hiddenSimpleExactG=true

#print axioms no_hidden_simple_contact
end
end RKResearch.Certified.MixedResidue.AAFour
end
