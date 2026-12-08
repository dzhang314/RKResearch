module

public import RKCert.ReviewedNative.ValuationChosenResidueIngress
public import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! A prescribed 1031-place is available in every characteristic-zero
field containing a clean opening. This needs neither an algebraic
diagonal nor any archive eliminant: only the quadratic opening itself. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment

local instance : Fact (Nat.Prime 1031) := ⟨by norm_num⟩

private theorem int_two_nonsquare (n : ℤ) : (2:ℤ)≠n*n := by
  intro h
  have no : ∀ a : ZMod 4, (2:ZMod 4)≠a*a := by decide
  let f : ℤ→+*ZMod 4 := Int.castRingHom _
  apply no (f n)
  simpa only [map_ofNat,map_mul] using congrArg f h

private def residueRoot : {r : ZMod 1031 // r*r=(2:ℤ)} := ⟨558,by decide⟩
private noncomputable def cleanResidue : Zsqrtd 2→+*ZMod 1031 := Zsqrtd.lift (d:=2) residueRoot

private theorem clean_residue_surjective : Function.Surjective cleanResidue := by
  intro z
  obtain ⟨n,hn⟩:=ZMod.natCast_zmod_surjective z
  exact ⟨(n:Zsqrtd 2),by simpa only [map_natCast] using hn⟩

private theorem clean_residue_opening : cleanResidue (1+Zsqrtd.sqrtd)=559 := by
  have h : cleanResidue (Zsqrtd.sqrtd : Zsqrtd 2)=558:=by
    simp only [cleanResidue,Zsqrtd.lift_apply_apply,Zsqrtd.re_sqrtd,Zsqrtd.im_sqrtd,
      Int.cast_zero,Int.cast_one,one_mul,zero_add,residueRoot]
  have e : cleanResidue (1+Zsqrtd.sqrtd)=(1:ZMod 1031)+558:=by rw [map_add,map_one,h]
  exact e.trans (by decide)

variable {K : Type*} [Field K] [CharZero K]

theorem clean_1031_place (u : K) (clean : u^2=1+2*u) :
    ∃ (T : ValuationSubring K) (U : T), (U:K)=u ∧
      IsLocalRing.residue T U=559 ∧ (1031:IsLocalRing.ResidueField T)=0 := by
  let r : {z : K // z*z=(2:ℤ)}:=⟨u-1,by
    have e : (u-1)*(u-1)=2:=by linear_combination clean
    simpa only [Int.cast_ofNat] using e⟩
  let φ : Zsqrtd 2→+*K:=Zsqrtd.lift r
  have inj : Function.Injective φ:=Zsqrtd.lift_injective r int_two_nonsquare
  obtain ⟨T,i,j,inside,reduce⟩:=
    RKResearch.Certified.ValuationChosenResidue.exists_domination φ inj cleanResidue clean_residue_surjective
  let U:=i (1+Zsqrtd.sqrtd)
  have rad : φ (Zsqrtd.sqrtd : Zsqrtd 2)=u-1:=by
    simp only [φ,Zsqrtd.lift_apply_apply,Zsqrtd.re_sqrtd,Zsqrtd.im_sqrtd,
      Int.cast_zero,Int.cast_one,zero_add,one_mul,r]
  have v : (U:K)=u:=by
    change (T.subtype.comp i) (1+Zsqrtd.sqrtd)=u
    rw [inside,map_add,map_one,rad]
    ring
  have res : IsLocalRing.residue T U=559:=by
    change ((IsLocalRing.residue T).comp i) (1+Zsqrtd.sqrtd)=559
    rw [reduce,RingHom.comp_apply,clean_residue_opening,map_ofNat]
  have hp : (1031:IsLocalRing.ResidueField T)=0:=by
    have e : (1031:ZMod 1031)=0:=by decide
    simpa only [map_ofNat,map_zero] using congrArg j e
  exact ⟨T,U,v,res,hp⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
