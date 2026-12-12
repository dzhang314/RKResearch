module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0PathTangent
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0ColumnCollect

@[expose] public section

/-! Differentiate the already paid all-diagonal residue identity.
These are the literal diagonal partials, not recomputed numerical
cofactors. No derivative coefficient list is expanded in this leaf. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Head
open Polynomial NormalizedTable VerticalCenter0Model VerticalCenter0Sparse
open IntegerPolyRootReplay

variable {R S : Type*} [CommRing R] [CommRing S]

noncomputable def rawZeroDiagonalPoly (u : R) (i : Fin 4) : R[X] :=
  archiveRawNormalizedR (X:R[X]) (C u) (0:R[X]) i

theorem literal_zero_g_derivative (u a : R) (i : Fin 4) :
    literalZeroRawG u a i=(rawZeroDiagonalPoly u i).derivative.eval a := by
  let P:=rawZeroDiagonalPoly u i
  let f : R[X]→+*R[X]:=compRingHom (X+C a)
  have hx : f (X:R[X])=X+C a := X_comp
  have hu : f (C u)=C u := C_comp
  have hz : f (0:R[X])=0 := map_zero f
  have q : f P=archiveRawNormalizedR (X+C a) (C u) (0:R[X]) i :=
    calc
      _=archiveRawNormalizedR (f (X:R[X])) (f (C u)) (f (0:R[X])) i :=
        archive_raw_normalized_R_map f (X:R[X]) (C u) (0:R[X]) i
      _=_ := by rw [hx,hu,hz]
  exact (congrArg (fun p : R[X]=>p.coeff 1) q).symm.trans (taylor_coeff_one a P)

private theorem raw_zero_diagonal_poly_map (f : R→+*S) (u : R) (i : Fin 4) :
    (rawZeroDiagonalPoly u i).map f=rawZeroDiagonalPoly (f u) i := by
  let e:=Polynomial.mapRingHom f
  have ex : e (X:R[X])=(X:S[X]) := Polynomial.map_X f
  have eu : e (C u)=C (f u) := Polynomial.map_C f
  change e (archiveRawNormalizedR (X:R[X]) (C u) (0:R[X]) i)=
    archiveRawNormalizedR (X:S[X]) (C (f u)) (0:S[X]) i
  rw [archive_raw_normalized_R_map e,ex,eu,map_zero]

theorem literal_zero_g_map (f : R→+*S) (u a : R) (i : Fin 4) :
    f (literalZeroRawG u a i)=literalZeroRawG (f u) (f a) i := by
  rw [literal_zero_g_derivative,literal_zero_g_derivative,←eval_map_apply,
    ←derivative_map,raw_zero_diagonal_poly_map]

/-- The integral coefficient derivative of a Horner list,
using B+X B' when the input is a+X B. -/
def zeroHeadListDeriv : ZP→ZP
  | []=>[]
  | _::tail=>IntegerPolyRootReplay.add tail (0::zeroHeadListDeriv tail)

private theorem derivative_zero_head_list (p : ZP) :
    (IntegerPolyRootReplay.eval p (X:R[X])).derivative=
      IntegerPolyRootReplay.eval (zeroHeadListDeriv p) (X:R[X]) := by
  induction p with
  | nil=>simp [IntegerPolyRootReplay.eval,zeroHeadListDeriv]
  | cons a b ih=>
    change (((a:ℤ):R[X])+X*IntegerPolyRootReplay.eval b (X:R[X])).derivative=
      IntegerPolyRootReplay.eval (IntegerPolyRootReplay.add b (0::zeroHeadListDeriv b)) (X:R[X])
    rw [derivative_add,derivative_intCast,zero_add,derivative_mul,derivative_X,one_mul,ih,
      IntegerPolyRootReplay.eval_add]
    simp only [IntegerPolyRootReplay.eval,Int.cast_zero,zero_add]

private theorem eval_zero_head_list (p : ZP) (x : R) :
    (IntegerPolyRootReplay.eval p (X:R[X])).eval x=IntegerPolyRootReplay.eval p x := by
  induction p with
  | nil=>simp [IntegerPolyRootReplay.eval]
  | cons a b ih=>
    let f:=evalRingHom x
    have fa : f ((a:ℤ):R[X])=(a:R) := map_intCast f a
    have fx : f (X:R[X])=x := eval_X
    have fb : f (IntegerPolyRootReplay.eval b (X:R[X]))=IntegerPolyRootReplay.eval b x := ih
    change f (((a:ℤ):R[X])+X*IntegerPolyRootReplay.eval b (X:R[X]))=
      ((a:ℤ):R)+x*IntegerPolyRootReplay.eval b x
    rw [map_add,map_mul,fa,fx,fb]

theorem actual_center_zero_diagonal_partial_residue (f : PointField→+*R) (a : R) (i : Fin 3) :
    literalZeroRawG (559:R) a i.castSucc=
      IntegerPolyRootReplay.eval (zeroHeadListDeriv (rawCenter0Residue i)) a := by
  have p : rawZeroDiagonalPoly (559:R) i.castSucc=
      IntegerPolyRootReplay.eval (rawCenter0Residue i) (X:R[X]) := by
    change archiveRawNormalizedR (X:R[X]) (C (559:R)) (0:R[X]) i.castSucc=_
    rw [map_ofNat]
    exact actual_center_zero_cofactor_residue (C.comp f) (X:R[X]) i
  rw [literal_zero_g_derivative,p,derivative_zero_head_list,eval_zero_head_list]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Head
