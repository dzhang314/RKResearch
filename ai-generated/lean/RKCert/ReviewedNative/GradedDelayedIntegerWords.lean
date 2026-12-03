module

public import RKCert.ReviewedNative.GradedDelayedBilinear
public import RKCert.ReviewedNative.GradedIntegralBasisPolys
public import RKCert.ReviewedNative.IntegerPackedExprEquality

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing GradedPathHeight.Wedges

def rawWord (w : List (Option ℤ)) : Expr:=.atom (wordCoeffs (w.map affine) 0)
def rawForm (p a q b s00 s10 s01 s11 : Expr) : Expr:=
  .plus (.minus (.minus (.times (.times p q) s00) (.times (.times a q) s10))
    (.times (.times p b) s01)) (.times (.times a b) s11)
def sample (x y : ℤ) (m : Bool) : Expr:=
  rawForm (rawWord (run3++run4)) (rawWord (from2 x++run4))
    (rawWord (run4++run3)) (rawWord (run4++from5 y))
    (rawWord ((from2 x++insert m)++from5 y)) (rawWord ((run3++insert m)++from5 y))
    (rawWord ((from2 x++insert m)++run3)) (rawWord ((run3++insert m)++run3))

variable {K : Type*} [Field K]

def castMark : Option ℤ→Option K:=Option.map (fun z:ℤ=>(z:K))

theorem rawWord_spec (g : K) (w : List (Option ℤ)) : Packing.read g (rawWord w)=scalar g (w.map castMark) := by
  change eval (wordCoeffs (w.map affine) 0) g=_
  rw [wordCoeffs_spec,scalar,List.map_map,List.map_map]
  have point (v : Option ℤ) : (mapOp (Int.castRingHom K) ∘ affine) v=(affine ∘ castMark) v:=by
    cases v <;> simp [mapOp,affine,castMark]
  rw [List.map_congr_left (fun v _=>point v)]

theorem sample_spec (g : K) (x y : ℤ) (m : Bool) :
    Packing.read g (sample x y m)=delayed (scalar g) (x:K) (y:K) m := by
  have transport (p a q b t0 t1 t2 t3 : Expr) :
      Packing.read g (rawForm p a q b t0 t1 t2 t3)=form (Packing.read g p) (Packing.read g a)
      (Packing.read g q) (Packing.read g b) (Packing.read g t0) (Packing.read g t1)
      (Packing.read g t2) (Packing.read g t3):=rfl
  have m3 : (run3 (K:=ℤ)).map (castMark (K:=K))=run3:=rfl
  have m4 : (run4 (K:=ℤ)).map (castMark (K:=K))=run4:=rfl
  have m2 : (from2 x).map (castMark (K:=K))=from2 (x:K):=rfl
  have m5 : (from5 y).map (castMark (K:=K))=from5 (y:K):=rfl
  have mi : (insert (R:=ℤ) m).map (castMark (K:=K))=insert m:=by cases m <;> simp [insert,castMark]
  simp only [sample,delayed,transport,rawWord_spec,List.map_append,m3,m4,m2,m5,mi]

end RKResearch.Certified.Graded.IntegralWord.Delayed
