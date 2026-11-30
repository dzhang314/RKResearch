module
public import SDIRKSevenFixedNodalMeanTape
public import SDIRKSevenSimpleGhostSound
public import SDIRKSevenActualSingularSquare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch.Certified.Graded.SDIRKSeven.Border
open RKResearch.Certified.Graded.SDIRKSeven.FractionFreeSquare
open scoped Polynomial BigOperators

noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [CharZero K]
local instance : Arithmetic K := ringArith K
local instance : Arithmetic Int := coeffIntArith
local instance : Arithmetic GhostV := ghostVArith
local instance (A : Type*) [Arithmetic A] : Arithmetic (List A) := listArith A

def fixedStrideVal (two : Bool) : K := if two then 2 else 1

def fixedModelScale (front two : Bool) (z u : K) : K :=
  120960*causalT z (causalPhaseCoeffs u front) (arithmeticCoeffs (fixedStrideVal two))

def fixedModelClocks (front two : Bool) (z u : K) : Fin 7→K :=
  let v : K := fixedStrideVal two
  let H := causalPhaseCoeffs u front
  let B := arithmeticCoeffs v
  let t := fixedModelScale front two z u
  ![t*(1+u),t*(if front then 1+2*u else 3-u),
    z*(120960*causalL z H B),z*(120960*causalM z H B),
    t*(z-1-2*v),t*(z-1-v),t*(z-1)]

def fixedModelPeer (two : Bool) : Fin 7 := if two then 6 else 5

theorem fixedOmittedRead (X : Fin 7→K) :
    ([X 0,X 1,X 2,X 4,X 5,X 6].map (fun a=>Polynomial.X-Polynomial.C a)).prod=
      omittedClockPoly X 3 := by
  have cut : Finset.univ.erase (3:Fin 7)=({0,1,2,4,5,6}:Finset (Fin 7)) := by decide
  rw [omittedClockPoly,cut]
  simp [Finset.prod_insert,show (0:Fin 7) ∉ ({1,2,4,5,6}:Finset _) by decide,
    show (1:Fin 7) ∉ ({2,4,5,6}:Finset _) by decide,
    show (2:Fin 7) ∉ ({4,5,6}:Finset _) by decide,
    show (4:Fin 7) ∉ ({5,6}:Finset _) by decide,
    show (5:Fin 7) ∉ ({6}:Finset _) by decide]

section Tape
variable {A : Type*} [Arithmetic A] (f : ProgramMap A K)

theorem fixedSingularTapes_read (front two : Bool) (z u : A) :
    let z₀ := f.f z
    let u₀ := f.f u
    let H := causalPhaseCoeffs u₀ front
    let B := arithmeticCoeffs (fixedStrideVal two)
    let cl := fixedModelClocks front two z₀ u₀
    let t := fixedModelScale front two z₀ u₀
    let q := fixedSingularTapes front two z u
    (causalQ z₀ H B=0 → f.f q.1=0) ∧
    (causalP z₀ H B=0 → f.f q.2.1=0) ∧
    f.f q.2.2.1=cl 3-cl (fixedModelPeer two) ∧
    f.f q.2.2.2=420*clockCardinal (z₀*t) cl 3 := by
  intro z₀ u₀ H B cl t q
  let v : A := numR (if two then 2 else 1)
  let h : Fin 3→A := if front then ghostBank false u else simpleZBank
  let k := ghostBank false v
  have vread : f.f v=fixedStrideVal two := by
    cases two <;> simp [v,fixedStrideVal,ProgramMap.num,native_num]
  have F (i : Fin 3) : f.f (h i)=2*H i := simpleFrontBank_read f front u i
  have R (i : Fin 3) : f.f (k i)=2*B i := by
    have r := ghostBank_read f false v i
    simpa only [vread,ghostBankScale,ghostBankGap,Bool.false_eq_true,↓reduceIte] using r
  let T := ghostBeta z h (ghostAdvance k) 0
  let L := ghostBeta z h (ghostAdvance k) 1
  let M := ghostBeta z (ghostAdvance h) k 1
  have hh (i : Fin 4) : f.f (ghostAdvance h i)=12*causalAdvance H i := by
    rw [ghostAdvance_read f]
    simp_rw [F,causalAdvance_scale]
    ring
  have kk (i : Fin 4) : f.f (ghostAdvance k i)=12*causalAdvance B i := by
    rw [ghostAdvance_read f]
    simp_rw [R,causalAdvance_scale]
    ring
  have tl (j : Nat) (hj : j<3) : f.f (ghostBeta z h (ghostAdvance k) j)=
      120960*betaCross z₀ H (causalAdvance B) j := by
    rw [ghostBeta_read f (by decide) (by decide) _ _ _ _ hj]
    simp_rw [F,kk,betaCross_scale]
    dsimp [z₀]
    ring
  have tt : f.f T=t := tl 0 (by decide)
  have ll : f.f L=120960*causalL z₀ H B := tl 1 (by decide)
  have mm : f.f M=120960*causalM z₀ H B := by
    dsimp [M]
    rw [ghostBeta_read f (by decide) (by decide) _ _ _ _ (by decide)]
    simp_rw [hh,R,betaCross_scale]
    dsimp [z₀,causalM]
    ring
  let x0 := T*(numR 1+u)
  let x1 := T*(if front then numR 1+numR 2*u else numR 3 ⊖ u)
  let x4 := T*(z ⊖ numR 1 ⊖ numR 2*v)
  let x5 := T*(z ⊖ numR 1 ⊖ v)
  let x6 := T*(z ⊖ numR 1)
  have x0r : f.f x0=cl 0 := by
    change f.f (T*(numR 1+u))=t*(1+u₀)
    simp [tt,ProgramMap.add,ProgramMap.mul,ProgramMap.num,native_num,u₀]
  have x1r : f.f x1=cl 1 := by
    change f.f x1=t*(if front then 1+2*u₀ else 3-u₀)
    cases front <;> simp [x1,tt,ProgramMap.add,ProgramMap.neg,ProgramMap.mul,ProgramMap.num,
      native_num,subR,sub_eq_add_neg,u₀]
  have x2r : f.f (z*L)=cl 2 := by rw [ProgramMap.mul,ll]; rfl
  have x3r : f.f (z*M)=cl 3 := by rw [ProgramMap.mul,mm]; rfl
  have x4r : f.f x4=cl 4 := by
    change f.f x4=t*(z₀-1-2*fixedStrideVal two)
    simp [x4,tt,ProgramMap.add,ProgramMap.neg,ProgramMap.mul,ProgramMap.num,native_num,
      subR,sub_eq_add_neg,z₀,vread]
  have x5r : f.f x5=cl 5 := by
    change f.f x5=t*(z₀-1-fixedStrideVal two)
    simp [x5,tt,ProgramMap.add,ProgramMap.neg,ProgramMap.mul,ProgramMap.num,native_num,
      subR,sub_eq_add_neg,z₀,vread]
  have x6r : f.f x6=cl 6 := by
    change f.f x6=t*(z₀-1)
    simp [x6,tt,ProgramMap.add,ProgramMap.neg,ProgramMap.mul,ProgramMap.num,native_num,
      subR,sub_eq_add_neg,z₀]
  refine ⟨?_,?_,?_,?_⟩
  · intro q0
    change f.f (ghostPairTapeQ z h k)=0
    rw [ghostPairTapeQ_read f z h k 2 2 H B F R,q0,mul_zero]
  · intro p0
    change f.f (ghostPairTapeP z h k)=0
    rw [ghostPairTapeP_read f z h k 2 2 H B F R,p0,mul_zero]
  · change f.f (z*M ⊖ (if two then x6 else x5))=_
    cases two <;>
      simp [subR,ProgramMap.add,ProgramMap.neg,x3r,x6r,x5r,fixedModelPeer,sub_eq_add_neg]
  · change f.f (fixedMeanSix (z*T) [x0,x1,z*L,x4,x5,x6])=_
    rw [fixedMeanSix_read,ProgramMap.mul,tt]
    simp only [List.map_cons,List.map_nil,x0r,x1r,x2r,x4r,x5r,x6r,clockCardinal]
    have r := fixedOmittedRead cl
    simp only [List.map_cons,List.map_nil] at r
    rw [r]
end Tape

section Check
variable {A : Type*} [Arithmetic A] (f : ProgramMap A K)

theorem fixedSingularDiff_false (front two : Bool) (z u w q p r c d : A)
    (nq nr nm : Int) (z0 : f.f z≠0) (nq0 : nq≠0) (nr0 : nr≠0) (nm0 : nm≠0)
    (hq : causalQ (f.f z) (causalPhaseCoeffs (f.f u) front) (arithmeticCoeffs (fixedStrideVal two))=0)
    (hp : causalP (f.f z) (causalPhaseCoeffs (f.f u) front) (arithmeticCoeffs (fixedStrideVal two))=0)
    (mean : let X := fixedModelClocks front two (f.f z) (f.f u)
      X 3=X (fixedModelPeer two) →
      clockCardinal (f.f z*fixedModelScale front two (f.f z) (f.f u)) X 3=0)
    (h1 : f.f (fixedSingularDiff front two z u w q p r c d nq nr nm).1=0)
    (h2 : f.f (fixedSingularDiff front two z u w q p r c d nq nr nm).2.1=0)
    (h3 : f.f (fixedSingularDiff front two z u w q p r c d nq nr nm).2.2=0) :
    False := by
  let t := fixedSingularTapes front two z u
  obtain ⟨q0,p0,rr,ir⟩ := fixedSingularTapes_read f front two z u
  change f.f (q*t.1+p*t.2.1 ⊖ (nq:A)*(if two then numR 1 else z)*w)=0 at h1
  change f.f ((nr:A)*t.2.2.1 ⊖ r*w)=0 at h2
  change f.f (c*w+d*t.2.2.2 ⊖ (nm:A))=0 at h3
  have nz : f.f (if two then numR 1 else z)≠0 := by
    cases two
    · exact z0
    · simpa [ProgramMap.num,native_num] using (one_ne_zero : (1:K)≠0)
  have hq0 : f.f t.1=0 := q0 hq
  have hp0 : f.f t.2.1=0 := p0 hp
  simp only [subR,ProgramMap.mul,ProgramMap.add,ProgramMap.neg,ProgramMap.int,hq0,hp0,
    mul_zero,zero_add,neg_eq_zero] at h1
  have w0 : f.f w=0 := (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (Int.cast_ne_zero.mpr nq0) nz)
  simp only [subR,ProgramMap.mul,ProgramMap.add,ProgramMap.neg,ProgramMap.int,w0,mul_zero,
    neg_zero,add_zero] at h2
  have rep := (mul_eq_zero.mp h2).resolve_left (Int.cast_ne_zero.mpr nr0)
  change f.f t.2.2.1=0 at rep
  rw [rr] at rep
  have m0 := mean (sub_eq_zero.mp rep)
  have i0 : f.f t.2.2.2=0 := by rw [ir,m0,mul_zero]
  simp only [subR,ProgramMap.mul,ProgramMap.add,ProgramMap.neg,ProgramMap.int,w0,i0,mul_zero,
    zero_add,neg_eq_zero] at h3
  exact (Int.cast_ne_zero.mpr nm0) h3
end Check

theorem no_fixed_singular_contact {front two : Bool} {z u : K} {p : FixedSingularCertificate}
    (receipt : fixedSingularPass front two p=true)
    (nq : p.contactScale≠0) (nr : p.repeatScale≠0) (nm : p.meanScale≠0)
    (hu : arithmeticKappa u=0) (hz : z≠0)
    (q : causalQ z (causalPhaseCoeffs u front) (arithmeticCoeffs (fixedStrideVal two))=0)
    (w : causalP z (causalPhaseCoeffs u front) (arithmeticCoeffs (fixedStrideVal two))=0)
    (mean : let X := fixedModelClocks front two z u
      X 3=X (fixedModelPeer two) →
      clockCardinal (z*fixedModelScale front two z u) X 3=0) : False := by
  let f := ghostVRead u hu
  let g := coeffListMap f z
  let x : List GhostV := [numR 0,numR 1]
  let y : List GhostV := [ghostVRoot]
  have xz := ghostListRead_root f z
  have yu := (ghostListRead_const f z ghostVRoot).trans (ghostVRead_root u hu)
  have h : ((fixedSingularDifference front two p).1.all ghostVZero=true ∧
      (fixedSingularDifference front two p).2.1.all ghostVZero=true) ∧
      (fixedSingularDifference front two p).2.2.all ghostVZero=true := by
    simpa only [fixedSingularPass,Bool.and_eq_true] using receipt
  have f0 (l : List GhostV) (p0 : l.all ghostVZero=true) : g.f l=0 :=
    coeffEval_of_zero f.f z l ghostVZero p0 (ghostVRead_zero u hu)
  refine fixedSingularDiff_false g front two x y (p.quartic.map ghostVLoad)
    (p.qWeight.map ghostVLoad) (p.pWeight.map ghostVLoad) (p.repeatQuot.map ghostVLoad)
    (p.quarticWeight.map ghostVLoad) (p.meanWeight.map ghostVLoad)
    p.contactScale p.repeatScale p.meanScale ?_ nq nr nm ?_ ?_ ?_
    (f0 _ h.1.1) (f0 _ h.1.2) (f0 _ h.2)
  · simpa only [show g.f x=z from xz] using hz
  · simpa only [show g.f x=z from xz,show g.f y=u from yu] using q
  · simpa only [show g.f x=z from xz,show g.f y=u from yu] using w
  · simpa only [show g.f x=z from xz,show g.f y=u from yu] using mean

#print axioms no_fixed_singular_contact
end
end RKResearch.Certified.MixedResidue.AAFour
end
