module

public import RKCert.ReviewedNative.SDIRK8FivePrefixMoments
public import RKCert.ReviewedNative.SDIRK8FirstFeedModel
public import RKCert.ReviewedNative.GradedPathHeightRowPrefix
public import RKCert.ReviewedNative.FiveSiteCardinalSquare

@[expose] public section
/-! The physical five-site obstruction for any admissible height cover
through seven. The five rows are singletons; neither their abscissae nor
their individual output weights are required to be distinct or live. -/
namespace RKResearch.Certified.Graded.FivePrefix
open GradedPathHeight GradedPathHeight.Words ShiftedWords CubicReads FiveSiteCardinal
open scoped Matrix BigOperators
variable {K : Type*} [Field K] [CharZero K] {n : ℕ}
variable {A : Matrix (Fin (n+1)) (Fin (n+1)) K} {b : Fin (n+1)→K}

omit [CharZero K] in
theorem first_two_reads (g : K) (D : Profile (edgeMatrix A g) b 7)
    (u : Fin 5→Fin (n+1)) (one : ∀ k,D.Alone k.val (u k)) :
    nodes A (u 0)=g ∧ D2 A (u 0)=g^2 ∧ D2 A (u 1)=firstQuadratic g (nodes A (u 1)) := by
  let h:=shift A g
  have val (i) : h i=nodes A i-g:=by change nodes A i-g*1=_;rw [mul_one]
  have cut : D.Col 1 h:=by
    rw [show h=(edgeMatrix A g) *ᵥ 1 from shift_is_first_power A g]
    simpa only [pow_one] using D.col_power (D.all_col (1:Fin (n+1)→K)) 1
  have cut2 : D.Col 2 (edgeMatrix A g *ᵥ h):=by simpa only [pow_one] using D.col_power cut 1
  have zero : h (u 0)=0:=by
    by_contra nz
    have hh:=cut _ (one 0).1 nz
    rw [(one 0).2.1] at hh
    exact (by decide : ¬1≤(0:Fin 5).val) hh
  have cz:=sub_eq_zero.mp ((val (u 0)).symm.trans zero)
  have off (i : Fin 5) (lt : i.val<2) : (edgeMatrix A g *ᵥ h) (u i)=0:=by
    by_contra nz
    have hh:=cut2 _ (one i).1 nz
    rw [(one i).2.1] at hh
    omega
  have z0:=off 0 (by decide)
  have z1:=off 1 (by decide)
  refine ⟨cz,?_,?_⟩
  · rw [shifted_defect]
    change g^2+2*g*h (u 0)+2*(edgeMatrix A g *ᵥ h) (u 0)-h (u 0)^2=_
    rw [zero,z0]
    ring
  · rw [shifted_defect]
    change g^2+2*g*h (u 1)+2*(edgeMatrix A g *ᵥ h) (u 1)-h (u 1)^2=_
    rw [val,z1,firstQuadratic]
    ring

/-- Five ordinary moments, three signed linear moments, and one signed
square are all paid by the original order-eight tree equations. -/
theorem physical_square (o : HasOrder 8 A b) (g : K) (D : Profile (edgeMatrix A g) b 7)
    (u : Fin 5→Fin (n+1)) (one : ∀ k,D.Alone k.val (u k)) :
    squareRead (fun i=>nodes A (u i)) (M g) (g^2) (firstQuadratic g (nodes A (u 1)))=0 := by
  let w:=bw (edgeMatrix A g) 3 b
  let r:=fun i=>40320*w (u i)
  let c:=fun i=>nodes A (u i)
  let d:=fun i=>D2 A (u i)
  have support : D.Row 4 w:=D.row_power D.true_row
  have pay (v : Fin (n+1)→K) : ∑ i,r i * v (u i)=40320*(w ⬝ᵥ v):=by
    rw [D.singleton_prefix_sum u one support,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _=>mul_assoc ..)
  have mass {k : ℕ} (hk : k≤4) : moment r c k=M g k:=
    (pay (fun i=>nodes A i^k)).trans (true_moments o g hk)
  have zero {k : ℕ} (hk : k≤2) : moment (fun i=>r i*d i) c k=0:=by
    change (∑ i,(r i*d i)*(c i)^k)=0
    simp only [mul_assoc]
    have h:=pay (fun i=>D2 A i*nodes A i^k)
    change (∑ i,r i*(d i*c i^k))=_ at h
    rw [h,defect_pays o g hk,mul_zero]
  have sq : ∑ i,r i*(d i)^2=0:=by
    have hh:=pay (fun i=>(D2 A i)^2)
    change (∑ i,r i*(d i)^2)=_ at hh
    rw [hh,squared_pays o g,mul_zero]
  have identity:=square_zero r c d (zero (by decide)) (zero (by decide))
    (zero (by decide)) sq
  have reads:=first_two_reads g D u one
  change squareRead c (M g) (g^2) (firstQuadratic g (nodes A (u 1)))=0
  rw [←reads.2.1,←reads.2.2]
  change squareRead c (M g) (d 0) (d 1)=0
  unfold squareRead readCorner readFour at identity ⊢
  simpa only [mass (k:=0) (by decide),mass (k:=1) (by decide),mass (k:=2) (by decide),
    mass (k:=3) (by decide),mass (k:=4) (by decide)] using identity

end RKResearch.Certified.Graded.FivePrefix
