module

public import RKCert.ReviewedNative.BivariatePackedColumnCertificate

@[expose] public section
namespace RKResearch.Certified.Graded.NativePencilProjection

open IntegerPolyRootReplay

/-- Do not decode a coefficient column if the other factor is absent. -/
def presentProduct (a b : ZP) : Packing.Expr :=
  match b with
  | [] => .atom []
  | _::_ => match a with
    | [] => .atom []
    | _::_ => .times (.atom a) (.atom b)

theorem presentProduct_read {R : Type*} [CommRing R] (x : R) (a b : ZP) :
    Packing.read x (presentProduct a b)=
      Packing.read x (.times (.atom a) (.atom b)) := by
  cases b with
  | nil => simp only [presentProduct,Packing.read,IntegerPolyRootReplay.eval,mul_zero]
  | cons c b =>
    cases a with
    | nil => simp only [presentProduct,Packing.read,IntegerPolyRootReplay.eval,zero_mul]
    | cons d a => rfl

theorem presentProduct_bound (a b : ZP) : Packing.bound (presentProduct a b)=
    Packing.bound (.times (.atom a) (.atom b)) := by
  have z : Packing.norm []=0 := rfl
  cases b with
  | nil => simp only [presentProduct,Packing.bound,z,Nat.mul_zero]
  | cons c b =>
    cases a with
    | nil => simp only [presentProduct,Packing.bound,z,Nat.zero_mul]
    | cons d a => rfl

def sparseConvolutionColumn (A B : List ZP) (n : ℕ) : ℕ → Packing.Expr
  | 0 => .atom []
  | k+1 => .plus (sparseConvolutionColumn A B n k)
    (presentProduct (A.getD k []) (B.getD (n-k) []))

theorem sparseConvolution_read {R : Type*} [CommRing R] (x : R) (A B : List ZP) (n k : ℕ) :
    Packing.read x (sparseConvolutionColumn A B n k)=
      Packing.read x (convolutionColumn A B n k) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sparseConvolutionColumn,convolutionColumn,Packing.read,presentProduct_read,ih]

theorem sparseConvolution_bound (A B : List ZP) (n k : ℕ) :
    Packing.bound (sparseConvolutionColumn A B n k)=
      Packing.bound (convolutionColumn A B n k) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sparseConvolutionColumn,convolutionColumn,Packing.bound,presentProduct_bound,ih]

def sparseSumProductColumn (A B E F : List ZP) (n : ℕ) : Packing.Expr :=
  .plus (sparseConvolutionColumn A E n (n+1)) (sparseConvolutionColumn B F n (n+1))

/-- Exactly the same check, with the same pre-evaluation coefficient
bound. Only definitionally zero multiplications have been skipped. -/
theorem sparse_sum_product_check (A B E F : List ZP) (n base : ℕ) (r : Packing.Expr) :
    Packing.equalCheck base (sparseSumProductColumn A B E F n) r =
      Packing.equalCheck base (sumProductColumn A B E F n) r := by
  simp only [Packing.equalCheck,sparseSumProductColumn,sumProductColumn,Packing.read,Packing.bound,
    sparseConvolution_read,sparseConvolution_bound]

end RKResearch.Certified.Graded.NativePencilProjection
