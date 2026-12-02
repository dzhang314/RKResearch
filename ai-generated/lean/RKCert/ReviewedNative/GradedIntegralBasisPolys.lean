module

public import RKCert.ReviewedNative.GradedIntegralCutTensors
public import RKCert.ReviewedNative.IntegerPolyRootReplay

@[expose] public section

/-! Univariate integer polynomials for genuine basis reads. The strict
slot multiplies by the unknown diagonal; each clock slot is marked by
an actual integer pair. No field divisions and no interpolation. -/
namespace RKResearch.Certified.Graded.IntegralWord
open SmallProjectiveCubicCut IntegerPolyRootReplay

def wordCoeffs : List (Option (Pair ℤ))→ℕ→ZP
  | [],j => [Int.ofNat (mass (j+1))]
  | none::ws,j => sub (wordCoeffs ws (j+1)) (0::wordCoeffs ws j)
  | some p::ws,j =>
    sub (scale ((j+1:ℕ)*p.z) (wordCoeffs ws (j+1))) (scale p.x (wordCoeffs ws j))

variable {R : Type*} [CommRing R]

theorem wordCoeffs_spec (g : R) (w : List (Option (Pair ℤ))) (j : ℕ) :
    eval (wordCoeffs w j) g=flow g (w.map (mapOp (Int.castRingHom R))) j := by
  induction w generalizing j with
  | nil => simp [wordCoeffs,flow,eval]
  | cons a w ih =>
    cases a with
    | none =>
      rw [wordCoeffs,eval_sub,eval,ih,ih]
      simp [mapOp,flow]
    | some p =>
      obtain ⟨x,z⟩ := p
      rw [wordCoeffs,eval_sub,eval_scale,eval_scale,ih,ih]
      simp [mapOp,flow,Int.cast_mul]

def bmark (b : Bool) : Pair R := if b then p1 else p0

private theorem cast_bmark (b : Bool) :
    mapOp (Int.castRingHom R) (some (bmark b))=some (bmark b) := by
  cases b <;> simp [mapOp,bmark,p1,p0]

private theorem cast_hops (n : ℕ) :
    (hops (R:=ℤ) n).map (mapOp (Int.castRingHom R))=hops n := by simp [hops,mapOp]

def coeff0 : ZP := wordCoeffs (hops 7) 0
def coeff1 (a : ℕ) (p : Bool) := wordCoeffs (hops a++some (bmark p)::hops (6-a)) 0
def coeff2 (a b : ℕ) (p q : Bool) :=
  wordCoeffs (hops a++some (bmark p)::(hops (b-a-1)++some (bmark q)::hops (6-b))) 0
def coeff3 (a b c : ℕ) (p q u : Bool) :=
  wordCoeffs (hops a++some (bmark p)::(hops (b-a-1)++some (bmark q)::
    (hops (c-b-1)++some (bmark u)::hops (6-c)))) 0

theorem eval_coeff0 (g : R) : eval coeff0 g=v0 g := by
  rw [coeff0,wordCoeffs_spec,cast_hops,v0]
theorem eval_coeff1 (g : R) (a : ℕ) (p : Bool) : eval (coeff1 a p) g=v1 g a (bmark p) := by
  simp only [coeff1,wordCoeffs_spec,List.map_append,List.map_cons,cast_hops,cast_bmark,v1]
theorem eval_coeff2 (g : R) (a b : ℕ) (p q : Bool) :
    eval (coeff2 a b p q) g=v2 g a b (bmark p) (bmark q) := by
  simp only [coeff2,wordCoeffs_spec,List.map_append,List.map_cons,cast_hops,cast_bmark,v2]
theorem eval_coeff3 (g : R) (a b c : ℕ) (p q u : Bool) :
    eval (coeff3 a b c p q u) g=v3 g a b c (bmark p) (bmark q) (bmark u) := by
  simp only [coeff3,wordCoeffs_spec,List.map_append,List.map_cons,cast_hops,cast_bmark,v3]

def coBi (a d : ℕ) (p q : Bool) :=
  sub (mul coeff0 (coeff2 a (d-1) p q)) (mul (coeff1 a p) (coeff1 (d-1) q))
def coRm (a c d : ℕ) (p q u : Bool) :=
  sub (mul coeff0 (coeff3 a (c-1) (d-1) p q u)) (mul (coeff1 a p) (coeff2 (c-1) (d-1) q u))
def coLm (a b d : ℕ) (p q u : Bool) :=
  sub (mul coeff0 (coeff3 a b (d-1) p q u)) (mul (coeff2 a b p q) (coeff1 (d-1) u))

theorem eval_coBi (g : R) (a d : ℕ) (p q : Bool) :
    eval (coBi a d p q) g=bil g a d (bmark p) (bmark q) := by
  simp only [coBi,eval_sub,eval_mul,eval_coeff0,eval_coeff1,eval_coeff2,bil]
theorem eval_coRm (g : R) (a c d : ℕ) (p q u : Bool) :
    eval (coRm a c d p q u) g=rightTri g a c d (bmark p) (bmark q) (bmark u) := by
  simp only [coRm,eval_sub,eval_mul,eval_coeff0,eval_coeff1,eval_coeff2,eval_coeff3,rightTri]
theorem eval_coLm (g : R) (a b d : ℕ) (p q u : Bool) :
    eval (coLm a b d p q u) g=leftTri g a b d (bmark p) (bmark q) (bmark u) := by
  simp only [coLm,eval_sub,eval_mul,eval_coeff0,eval_coeff1,eval_coeff2,eval_coeff3,leftTri]

end RKResearch.Certified.Graded.IntegralWord
