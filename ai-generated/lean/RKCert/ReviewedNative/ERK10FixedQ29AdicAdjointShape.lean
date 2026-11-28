module

public import RKCert.ReviewedNative.ERK10FixedQ29AdicAnn4Words

@[expose] public section
namespace RKResearch.Certified.ERK10FixedQ29Adic.Physical
open Nonlinear Polynomial
open scoped BigOperators Ring
noncomputable section
set_option maxHeartbeats 650000
variable {R : Type*} [CommRing R]

def rawWordGrade (k : Word) : ℕ :=
  if k.val<4 then k.val else if k.val<6 then k.val-2 else 4

def wordTape (l : List R) (n : ℕ) : R := (l[n]?).getD 0
def powerSeries (f : ℕ→R) (n : ℕ) (y : R) : R :=
  ∑ d ∈ Finset.range n, f d*y^d
def primitiveSeries (f : ℕ→R) (n : ℕ) (y : R) : R :=
  ∑ d ∈ Finset.range n, f d*Ring.inverse ((d+1:ℕ):R)*y^(d+1)

/-- Exact nominal and defect degree accounting, in the original raw words.
A grade g word has g+1 score coefficients and max(g-1,0) cofactor
coefficients. Its image has g cofactor coefficients and at most one
degree-five Jacobi correction, which is possible only at grade four. -/
structure WordAdjointShape (c a b : R) (k : Word) where
  nominal : ℕ→R
  defectIn : ℕ→R
  defectOut : ℕ→R
  jacobiGain : R
  gainGrade : rawWordGrade k≠4 → jacobiGain=0
  input : ∀ y w u : R, wordLine c a b y w u k =
    w*powerSeries nominal (rawWordGrade k+1) y+
    u*powerSeries defectIn (rawWordGrade k-1) y
  output : ∀ y w u : R, targetLine c a b y w u k =
    w*primitiveSeries nominal (rawWordGrade k+1) y+
    u*powerSeries defectOut (rawWordGrade k) y+w*jacobiGain*jacobiJ y

def coeffModelP (c a b : R) : List R :=
  let i3 := (3:R)⁻¹ʳ
  let e := headK c b*(4*bOverA a b*i3-2)
  [-a*e,a*a⁻¹ʳ*(2*i3+e)]

def coeffModelR (c a b : R) : List R :=
  let s := bOverA a b
  let t := cOverA c a
  let k := headK c b
  let g := k*(s^2-2)
  let h := s*k*(s*k-t*k-t+2)*(headDelta c a b)⁻¹ʳ
  [a^2*(-g-h*s),a^2*a⁻¹ʳ*(g+h*(1+s)),a^2*(a⁻¹ʳ)^2*((2:R)⁻¹ʳ-h)]

def coeffModelQ (c a b : R) : List R :=
  let s := bOverA a b
  let k := headK c b
  let h := s*k*(headDelta c a b)⁻¹ʳ
  [a^2*(-k+h*s),a^2*a⁻¹ʳ*(k-h*(1+s)),a^2*(a⁻¹ʳ)^2*h]

def coeffZNominal (c : R) : List R := [0,0,c^2,-2*c,1]
def coeffGNominal (c : R) : List R :=
  let d := (26:R)
  let i2 := (2:R)⁻¹ʳ
  [0,-d*c^2*i2,c^2*i2+3*c*d*i2,-(d+3*c*i2),1]

def coeffZInput (c a b : R) : List R :=
  let n0 := headN0 c a b
  let n1 := headN1 c a b
  [c*n0,c*n1-n0,-n1]

def coeffGInput (c a : R) : List R :=
  let d := (26:R)
  let h := 2-cOverA c a
  [h*d*c,-h*(d+c),h]

def primitiveZGain (c : R) := -antiderivativeM c c*(jacobiJ c)⁻¹ʳ

def wordAdjointShape0 (c a b : R) : WordAdjointShape c a b 0 where
  nominal := wordTape [1]
  defectIn := wordTape []
  defectOut := wordTape []
  jacobiGain := 0
  gainGrade := fun _=>rfl
  input := by
    intro y w u
    change w=_
    simp [rawWordGrade,powerSeries,wordTape,Finset.sum_range_succ]

  output := by
    intro y w u
    change w*y=_
    simp [rawWordGrade,primitiveSeries,powerSeries,wordTape,Finset.sum_range_succ, jacobiJ] <;> ring

def wordAdjointShape1 (c a b : R) : WordAdjointShape c a b 1 where
  nominal := wordTape [0,1]
  defectIn := wordTape []
  defectOut := wordTape [1]
  jacobiGain := 0
  gainGrade := fun _=>rfl
  input := by
    intro y w u
    change y*w=_
    simp [rawWordGrade,powerSeries,wordTape,Finset.sum_range_succ] <;> ring
  output := by
    intro y w u
    change w*y^2*(2:R)⁻¹ʳ+u=_
    simp [rawWordGrade,primitiveSeries,powerSeries,wordTape,Finset.sum_range_succ, jacobiJ] <;> ring

def wordAdjointShape2 (c a b : R) : WordAdjointShape c a b 2 where
  nominal := wordTape [0,0,1]
  defectIn := wordTape []
  defectOut := wordTape (coeffModelP c a b)
  jacobiGain := 0
  gainGrade := fun _=>rfl
  input := by
    intro y w u
    change y^2*w=_
    simp [rawWordGrade,powerSeries,wordTape,Finset.sum_range_succ] <;> ring
  output := by
    intro y w u
    change w*y^3*(3:R)⁻¹ʳ+u*a*modelP c a b (y*a⁻¹ʳ)=_
    simp [rawWordGrade,primitiveSeries,powerSeries,wordTape,Finset.sum_range_succ,coeffModelP,modelP, jacobiJ] <;> ring

def wordAdjointShape3 (c a b : R) : WordAdjointShape c a b 3 where
  nominal := wordTape [0,0,0,1]
  defectIn := wordTape []
  defectOut := wordTape (coeffModelR c a b)
  jacobiGain := 0
  gainGrade := fun _=>rfl
  input := by
    intro y w u
    change y^3*w=_
    simp [rawWordGrade,powerSeries,wordTape,Finset.sum_range_succ] <;> ring
  output := by
    intro y w u
    change w*y^4*(4:R)⁻¹ʳ+u*a^2*modelR c a b (y*a⁻¹ʳ)=_
    simp [rawWordGrade,primitiveSeries,powerSeries,wordTape,Finset.sum_range_succ,coeffModelR,modelR, jacobiJ] <;> ring

def wordAdjointShape4 (c a b : R) : WordAdjointShape c a b 4 where
  nominal := wordTape []
  defectIn := wordTape [1]
  defectOut := wordTape [-headK c b*a,headK c b]
  jacobiGain := 0
  gainGrade := fun _=>rfl
  input := by
    intro y w u
    change u=_
    simp [rawWordGrade,powerSeries,wordTape,Finset.sum_range_succ] <;> ring
  output := by
    intro y w u
    change u*headK c b*(y-a)=_
    simp [rawWordGrade,primitiveSeries,powerSeries,wordTape,Finset.sum_range_succ, jacobiJ] <;> ring

def wordAdjointShape5 (c a b : R) : WordAdjointShape c a b 5 where
  nominal := wordTape []
  defectIn := wordTape [0,1]
  defectOut := wordTape (coeffModelQ c a b)
  jacobiGain := 0
  gainGrade := fun _=>rfl
  input := by
    intro y w u
    change y*u=_
    simp [rawWordGrade,powerSeries,wordTape,Finset.sum_range_succ] <;> ring
  output := by
    intro y w u
    change u*a^2*modelQ c a b (y*a⁻¹ʳ)=_
    simp [rawWordGrade,primitiveSeries,powerSeries,wordTape,Finset.sum_range_succ,coeffModelQ,modelQ, jacobiJ] <;> ring

theorem rawWordGrade_le4 (k : Word) : rawWordGrade k≤4 := by
  fin_cases k <;> decide

theorem rawWordGrade_first (k : Word) (hk : k.val<4) : rawWordGrade k=k.val := by
  simp only [rawWordGrade,if_pos hk]

theorem rawWordGrade_mid (k : Word) (hl : 4≤k.val) (hu : k.val<6) :
    rawWordGrade k=k.val-2 := by
  simp only [rawWordGrade,if_neg (Nat.not_lt.mpr hl),if_pos hu]

theorem rawWordGrade_last (k : Word) (hk : 6≤k.val) : rawWordGrade k=4 := by
  simp only [rawWordGrade,if_neg (show ¬k.val<4 by omega),if_neg (Nat.not_lt.mpr hk)]

end
end RKResearch.Certified.ERK10FixedQ29Adic.Physical

#print axioms RKResearch.Certified.ERK10FixedQ29Adic.Physical.wordAdjointShape2
#print axioms RKResearch.Certified.ERK10FixedQ29Adic.Physical.wordAdjointShape3
#print axioms RKResearch.Certified.ERK10FixedQ29Adic.Physical.wordAdjointShape5
