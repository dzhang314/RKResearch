module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1StripFit

@[expose] public section

/-! The sum of exact band packs can instead be checked by short
diagonal strips. The coefficientwise sum is zero-extended using
the existing signed integer list addition; no values occur here. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
open IntegerPolyRootReplay

def centerOneStripSum : List ZP→ZP
  | []=>[]
  | p::ps=>IntegerPolyRootReplay.add p (centerOneStripSum ps)

theorem eval_center_one_strip_sum {R : Type*} [CommRing R] (x : R) (ps : List ZP) :
    eval (centerOneStripSum ps) x=(ps.map (fun p=>eval p x)).sum := by
  induction ps with
  | nil=>rfl
  | cons p ps ih=>
    simp only [centerOneStripSum,eval_add,ih,List.map_cons,List.sum_cons]

theorem center_one_band_pack_is_strip_eval (B : ℤ) (d : ℕ) (s : List (ℤ×ℕ)) :
    (joinDiagonalStrips B d s).1=eval (s.map Prod.fst) (B^d) := by
  induction s with
  | nil=>rfl
  | cons z s ih=>
    simp only [joinDiagonalStrips,List.map_cons,eval,Int.cast_id,ih]

theorem center_one_band_sum_by_strips (B : ℤ) (d : ℕ) (bands : List (List (ℤ×ℕ))) :
    (bands.map (fun s=>(joinDiagonalStrips B d s).1)).sum=
      eval (centerOneStripSum (bands.map (List.map Prod.fst))) (B^d) := by
  induction bands with
  | nil=>rfl
  | cons s bands ih=>
    simp only [List.map_cons,List.sum_cons,centerOneStripSum,eval_add]
    rw [center_one_band_pack_is_strip_eval B d s, ih]

/-- Allow one already checked packed endpoint to be represented by
its digits, without requiring it to have been defined as a join. -/
theorem center_one_pack_sum_of_strip_reads (T : ℤ) (values : List ℤ) (tapes : List ZP)
    (h : values=tapes.map (fun p=>eval p T)) :
    values.sum=eval (centerOneStripSum tapes) T := by
  rw [h,eval_center_one_strip_sum]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
