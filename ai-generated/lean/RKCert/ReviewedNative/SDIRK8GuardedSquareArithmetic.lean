module

public import RKCert.ReviewedNative.SDIRK8GuardedSquareCode
public import RKCert.ReviewedNative.ScalarFibreGuardedReceipt

@[expose] public section
namespace RKResearch.Certified.Graded.GuardedSquare
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing
local notation "val" => IntegerPolyRootReplay.eval

def productExpr (a b : Matrix (Fin 5) (Fin 5) ZP) (i j : Fin 5) : Expr :=
  let term k:=Expr.times (.atom (a i k)) (.atom (b k j))
  .plus (term 0) (.plus (term 1) (.plus (term 2) (.plus (term 3) (term 4))))

theorem product_value {R : Type*} [CommRing R] (x : R) (a b : Matrix (Fin 5) (Fin 5) ZP) (i j : Fin 5) :
    Packing.read x (productExpr a b i j)=((a.map (fun p=>val p x))*(b.map (fun p=>val p x))) i j:=by
  simp [productExpr,Packing.read,Matrix.mul_apply,Fin.sum_univ_succ]

theorem det_unit {R : Type*} [CommRing R] (M W : Matrix (Fin 5) (Fin 5) R) (right : M*W=1) : IsUnit M.det:=by
  have h : M.det*W.det=1:=by rw [←Matrix.det_mul,right,Matrix.det_one]
  exact isUnit_iff_exists_inv'.mpr ⟨W.det,(mul_comm _ _).trans h⟩
end RKResearch.Certified.Graded.GuardedSquare
