module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38AffineLimb
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38MomentBankWindow

@[expose] public section

/-! Affine moment rows may be certified independently of their
rear-power join. Each row has a single named common scale and
only reads the already fitted diagonal-power coefficient slots. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial
open VerticalCenter1Model (centerOneCubic)
open scoped BigOperators

variable {R : Type*} [CommRing R]

def i38AffineMomentTerms (weights : Fin 8→ℤ×ℤ) (Gpow : Fin 8→A01Window)
    (j : ℕ) : List I38AffineTerm :=
  List.ofFn (fun k=>⟨weights k,Gpow k j⟩)

def i38AffineMomentRow (N : ℕ) (weights : Fin 8→ℤ×ℤ) (Gpow : Fin 8→A01Window)
    (j : ℕ) : A01Scaled :=
  i38AffineRow N (i38AffineMomentTerms weights Gpow j)

theorem i38_affine_moment_row_read (a u w : R) (inverse : w*(1470:R)=1)
    (clean : u^2=1+2*u) (N : ℕ) (weights : Fin 8→ℤ×ℤ) (Gpow : Fin 8→A01Window)
    (G : R[X]) (j : ℕ)
    (bound : ∀k,(Gpow k j).exponent≤N)
    (fit : ∀k,a01UnitRead a u w (Gpow k j)=(G^k.val).coeff j) :
    a01UnitRead a u w (i38AffineMomentRow N weights Gpow j)=
      ∑ k : Fin 8,i38MomentAffineRead u (weights k)*(G^k.val).coeff j := by
  have e : ∀t∈i38AffineMomentTerms weights Gpow j,t.value.exponent≤N := by
    intro t h
    obtain ⟨k,rfl⟩:=List.mem_ofFn.mp h
    exact bound k
  rw [i38AffineMomentRow,i38_affine_row_read a u w inverse clean N _ e]
  simp only [i38AffineMomentTerms,List.map_ofFn,List.sum_ofFn,Function.comp_apply,fit]

def i38JoinMomentRows (n : ℕ) (Spow rows : Fin 4→A01Scaled) : A01Scaled :=
  i38FiniteScalarSum (fun r=>if r.val≤n then a01ScaledMul (Spow r) (rows r) else a01ScaledCast 0)

theorem i38_join_moment_rows_read (a u w : R) (inverse : w*(1470:R)=1)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0) (G : R[X]) (s : R)
    (Spow rows : Fin 4→A01Scaled) (kind : MomentSlot) (wf wr rear front : Bool) (n : ℕ)
    (sfit : ∀r,a01UnitRead a u w (Spow r)=s^r.val)
    (rfit : ∀r : Fin 4,r.val≤n→a01UnitRead a u w (rows r)=
      ∑ k : Fin 8,i38MomentAffineRead u (i38MomentWeightInt kind wf wr rear front r k)*
        (G^k.val).coeff (n-r.val)) :
    a01UnitRead a u w (i38JoinMomentRows n Spow rows)=
      (a01PairTable G (historicalWord kind) (i38StockLeg G (C u) wf)
        (i38StockLeg G (1+C s*X) wr) rear front).coeff n := by
  have cu : (C u)^2=1+2*C u := by
    simpa only [map_pow,map_add,map_one,map_mul,map_ofNat] using congrArg (C : R→+*R[X]) clean
  rw [←i38_separated_moment_read G (C u) (C s*X) cu,i38_separated_moment_coefficient]
  unfold i38JoinMomentRows
  rw [i38_finite_scalar_sum_read a u w inverse clean cubic]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : r.val≤n
  · simp only [h,if_true,a01_unit_read_mul a u w inverse clean cubic,sfit,rfit r h]
  · simp only [h,if_false,a01_unit_read_cast,Int.cast_zero]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
