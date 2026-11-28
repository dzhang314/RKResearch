module

public import RKCert.ReviewedNative.ERK10FixedQ29AdicAdjointHost
public import RKCert.ReviewedNative.ERK10FixedQ29AdicOrderBush

@[expose] public section
namespace RKResearch.Certified.ERK10FixedQ29Adic.Physical
open Nonlinear Polynomial
open scoped BigOperators Ring
noncomputable section
set_option maxHeartbeats 520000
variable {R : Type*} [CommRing R]

/-- Literal retained decoder has zero constant read for every nonleaf.
Thus all high edges can be assembled from just the three monomial gaps. -/
theorem actual_high_edge_formula (c a b : R) (t : RKCert.Tree) (ht : 1 < t.order) :
    let q:=(actualHost c a b).retainedPoly (retainedTreeProfile c a b t)
    let D:=rawTreeErr c a b t
    rawTreeEdge c a b t=rawTransact (actualK c a b) D+
      (fun i=>(treeScale t:R)*forwardPowerGap c a b (t.order-1) i)+
      (fun i=>-q.c1*forwardPowerGap c a b 1 i)+
      (fun i=>-q.c2*forwardPowerGap c a b 2 i) := by
  let q:=(actualHost c a b).retainedPoly (retainedTreeProfile c a b t)
  let D:=rawTreeErr c a b t
  let x:=rawClock c a b
  let K:=actualK c a b
  let m:=t.order-1
  let σ: R:=treeScale t
  have hm : m+1=t.order := by unfold m; omega
  have hn : m≠0 := by unfold m; omega
  have q0 : q.c0=0 := by
    change retainedTreeProfile c a b t 0=0
    rw [retained_origin_model]
    unfold treeModel
    change σ*(0:R)^m=0
    rw [zero_pow hn,mul_zero]
  have qE : (fun j=>q.eval (x j))=(fun j=>q.c1*x j+q.c2*(x j)^2+0*x j) := by
    funext j
    rw [Quad.eval,q0]
    ring
  have qJ (j : Site) :
      q.primitive (x j)=q.c1*(x j)^2*(2:R)⁻¹ʳ+q.c2*(x j)^3*(3:R)⁻¹ʳ := by
    rw [Quad.primitive,q0,zero_mul,zero_add]
  have dE : rawTreeProfile c a b t=(fun j=>1*D j+σ*(x j)^m+0*x j) := by
    funext j
    change rawTreeProfile c a b t j=
      1*(rawTreeProfile c a b t j-σ*(x j)^m)+σ*(x j)^m+0*x j
    ring
  funext i
  have hE:=rawTreeEdge_block c a b t i
  change rawTreeEdge c a b t i=q.primitive (x i)-
    rawTransact K (fun j=>q.eval (x j)) i+
    rawTransact K (rawTreeProfile c a b t) i-rawTreePrimitive c a b t i at hE
  rw [hE,qJ,qE,rawTransact_combine K x (fun j=>(x j)^2) x q.c1 q.c2 0,
    dE,rawTransact_combine K D (fun j=>(x j)^m) x 1 σ 0]
  simp only [forwardPowerGap,Pi.add_apply,pow_one,rawTreePrimitive,treePrim]
  have hM : t.order-1+1=t.order := by simpa only [m] using hm
  rw [hM]
  norm_num
  ring

section Actual
variable (ρ : R→+*F) [IsLocalHom ρ] (c a b : R)
variable (hp : (decic R).eval c=0) (hc : ρ c=2) (ha : ρ a=11) (hb : ρ b=20)
variable (hRoot : (headQuadratic c).eval a=0) (hOther : b=headSum c-a)
include ρ hp hc ha hb hRoot hOther

theorem actual_high_edge (t : RKCert.Tree) (h5 : 5 ≤ t.order) (h9 : t.order ≤ 9)
    (he : rawAnn c a b (10-t.order) (rawTreeErr c a b t)) :
    rawAnn c a b (9-t.order) (rawTreeEdge c a b t) := by
  let q:=(actualHost c a b).retainedPoly (retainedTreeProfile c a b t)
  let j:=9-t.order
  have hj : j ≤ 4 := by unfold j; omega
  have hJ : j+1=10-t.order := by unfold j;omega
  have D := actual_rawTransact_ann ρ c a b hp hc ha hb hRoot hOther j hj _ (hJ.symm ▸ he)
  have G (i : ℕ) (hI : 0 < i) (hD : i+j ≤ 8) :
      rawAnn c a b j (forwardPowerGap c a b i) :=
    actual_forwardPowerGap_ann ρ c a b hp hc ha hb hRoot hOther i j hI hj hD
  rw [actual_high_edge_formula c a b t (by omega)]
  exact rawAnn_add c a b
    (rawAnn_add c a b
      (rawAnn_add c a b D (rawAnn_scale c a b (treeScale t:R)
        (G (t.order-1) (by omega) (by unfold j;omega))))
      (rawAnn_scale c a b (-q.c1) (G 1 (by omega) (by omega))))
    (rawAnn_scale c a b (-q.c2) (G 2 (by omega) (by omega)))

theorem actual_minimal_edges : MinimalEdgeReceipts c a b :=
  ⟨actual_low_edge ρ c a b hp hc ha hb hRoot hOther,
    actual_fourth_edge ρ c a b hp hc ha hb hRoot hOther,
    actual_high_edge ρ c a b hp hc ha hb hRoot hOther⟩

/-- End-to-end local-coefficient order-ten theorem with only the actual
root/residue hypotheses. All physical edge receipts are proved above. -/
theorem actual_exact10 :
    RKResearch.ERK (tableau15 c a b (actualK c a b)) ∧
    RKResearch.HasOrder 10 (tableau15 c a b (actualK c a b)) (tableauWeights c a b) ∧
    ¬ RKResearch.HasOrder 11 (tableau15 c a b (actualK c a b)) (tableauWeights c a b) :=
  actual_exact10_of_three_edges ρ c a b hp hc ha hb hRoot hOther
    (actual_minimal_edges ρ c a b hp hc ha hb hRoot hOther)

/-- The same actual endpoint carries a unit next-order discrepancy. -/
theorem actual_exact10_unit_bush :
    IsUnit (((physicalBush 10).density:R)*
      RKCert.weight (tableau15 c a b (actualK c a b)) (tableauWeights c a b) (physicalBush 10)-1) :=
  actual_bush_failure_unit ρ c a b hp hc ha hb
    (actual_minimal_edges ρ c a b hp hc ha hb hRoot hOther)

end Actual
end
end RKResearch.Certified.ERK10FixedQ29Adic.Physical

#print axioms RKResearch.Certified.ERK10FixedQ29Adic.Physical.actual_high_edge
#print axioms RKResearch.Certified.ERK10FixedQ29Adic.Physical.actual_minimal_edges
#print axioms RKResearch.Certified.ERK10FixedQ29Adic.Physical.actual_exact10
#print axioms RKResearch.Certified.ERK10FixedQ29Adic.Physical.actual_exact10_unit_bush
