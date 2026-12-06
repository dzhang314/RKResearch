module

public import RKCert.ReviewedNative.ValuationChosenResidueIngress
public import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

@[expose] public section

/-! The clean quadratic alone selects the prescribed residue place.
No tableau, eliminant, diagonal algebraicity, or valuation hypothesis
on any other parameter is needed. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Sqrt2Section

local instance : Fact (Nat.Prime 1031) := ⟨by norm_num⟩

abbrev Base := Zsqrtd 2

def firstOpening : Base := 1+Zsqrtd.sqrtd

def residueRoot : {r : ZMod 1031 // r*r=(2:ℤ)} :=
  ⟨558,by decide⟩

noncomputable def residue : Base→+*ZMod 1031 :=
  Zsqrtd.lift (d:=2) residueRoot

theorem residue_firstOpening : residue firstOpening=(559:ZMod 1031) := by
  have h : residue (Zsqrtd.sqrtd : Base)=(558:ZMod 1031) := by
    simp only [residue,Zsqrtd.lift_apply_apply,Zsqrtd.re_sqrtd,Zsqrtd.im_sqrtd,
      Int.cast_zero,Int.cast_one,one_mul,zero_add,residueRoot]
  have e : residue firstOpening=(1:ZMod 1031)+558 := by
    rw [firstOpening,map_add,map_one,h]
  exact e.trans (by decide)

private theorem integer_two_nonsquare (n : ℤ) : (2:ℤ)≠n*n := by
  intro h
  have no : ∀ a : ZMod 4, (2:ZMod 4)≠a*a := by decide
  let f : ℤ→+*ZMod 4 := Int.castRingHom _
  apply no (f n)
  simpa only [map_ofNat,map_mul] using congrArg f h

theorem residue_surjective : Function.Surjective residue := by
  intro z
  obtain ⟨n,hn⟩ := ZMod.natCast_zmod_surjective z
  exact ⟨(n:Base),by simpa only [map_natCast] using hn⟩

/-- The chosen place extends the finite section's specified
coefficient residue, not just its residue characteristic. -/
theorem sqrt2_prescribed_place {K : Type*} [Field K]
    (φ : Base→+*K) (inj : Function.Injective φ) :
    ∃ (T : ValuationSubring K) (i : Base→+*T)
      (j : ZMod 1031→+*IsLocalRing.ResidueField T),
      T.subtype.comp i=φ ∧ (IsLocalRing.residue T).comp i=j.comp residue ∧
      CharP (IsLocalRing.ResidueField T) 1031 ∧
      IsLocalRing.residue T (i firstOpening)=(559:IsLocalRing.ResidueField T) := by
  obtain ⟨T,i,j,inside,reduce⟩ :=
    RKResearch.Certified.ValuationChosenResidue.exists_domination φ inj residue residue_surjective
  have char : CharP (IsLocalRing.ResidueField T) 1031 := by
    apply (CharP.charP_iff_prime_eq_zero (by norm_num : Nat.Prime 1031)).2
    have h : ((1031:Nat):ZMod 1031)=0 := by decide
    simpa only [map_natCast,map_zero] using congrArg j h
  refine ⟨T,i,j,inside,reduce,char,?_⟩
  change ((IsLocalRing.residue T).comp i) firstOpening=_
  rw [reduce,RingHom.comp_apply,residue_firstOpening,map_ofNat]

variable {K : Type*} [Field K] [CharZero K]

private def quadratic_sqrt2 (u : K) (q : u^2=1+2*u) :
    {r : K // r*r=(2:ℤ)} :=
  ⟨u-1,by
    have h : (u-1)*(u-1)=(2:K) := by
      calc
        _=u^2-2*u+1 := by ring
        _=_ := by rw [q]; ring
    simpa only [Int.cast_ofNat] using h⟩

/-- The actual root of the clean quadratic determines an injective
copy of the same coefficient ring in any characteristic-zero field. -/
theorem quadratic_opening_embedding (u : K) (q : u^2=1+2*u) :
    ∃ φ : Base→+*K, Function.Injective φ ∧ φ firstOpening=u := by
  let r := quadratic_sqrt2 u q
  let φ : Base→+*K := Zsqrtd.lift r
  have inj : Function.Injective φ := Zsqrtd.lift_injective r integer_two_nonsquare
  have radical : φ (Zsqrtd.sqrtd : Base)=u-1 := by
    simp only [φ,Zsqrtd.lift_apply_apply,Zsqrtd.re_sqrtd,Zsqrtd.im_sqrtd,
      Int.cast_zero,Int.cast_one,zero_add,one_mul,r,quadratic_sqrt2]
  have opening : φ firstOpening=u := by
    rw [firstOpening,map_add,map_one,radical]
    ring
  exact ⟨φ,inj,opening⟩

/-- Prescribe the 1031 place using only the actual clean opening.
The valuation ring belongs to the original field, even if other
elements are transcendental over the embedded coefficient ring. -/
theorem quadratic_opening_oriented_place (u : K) (q : u^2=1+2*u) :
    ∃ (T : ValuationSubring K) (i : Base→+*T)
      (j : ZMod 1031→+*IsLocalRing.ResidueField T),
      CharP (IsLocalRing.ResidueField T) 1031 ∧
      Function.Injective (T.subtype.comp i) ∧
      (T.subtype.comp i) firstOpening=u ∧
      (IsLocalRing.residue T).comp i=j.comp residue ∧
      IsLocalRing.residue T (i firstOpening)=(559:IsLocalRing.ResidueField T) := by
  obtain ⟨φ,inj,op⟩ := quadratic_opening_embedding u q
  obtain ⟨T,i,j,inside,reduce,char,res⟩ := sqrt2_prescribed_place φ inj
  exact ⟨T,i,j,char,by simpa only [inside] using inj,
    by simpa only [inside] using op,reduce,res⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Sqrt2Section
