
module

public import BetaIntegralBridge
public import CardPayout
public import NativeCloneClocks

@[expose] public section

namespace ERKPhysical.BetaTables
open Cards ClockMesh Polynomial Finset
set_option maxRecDepth 16000
set_option maxHeartbeats 160000

def nSite (r : Fin 3) : Nat := 8+r.val
def toTen (r : Fin 3) (k : Fin (nSite r)) : Fin 10 :=
  ⟨k.val, by have := k.isLt; unfold nSite at this; omega⟩
noncomputable def siteβ (r : Fin 3) (k : Fin (nSite r)) : ℝ := node (toTen r k)
noncomputable def realBankNodes (r : Fin 3) : List ℝ := (bankNodeIds[r.val]!).toList.map v
noncomputable def massβ (r : Fin 3) (m : Nat) (k : Fin (nSite r)) : ℝ := v (wID r.val m k.val)

theorem siteDistinct (r : Fin 3) : Function.Injective (siteβ r) := by
  intro i j e
  exact Fin.ext (congrArg (fun k:Fin 10=>k.val) (distinct_nodes e))

private theorem bankAddr (r : Fin 3) (k : Fin (nSite r)) :
    (bankNodeIds[r.val]!)[k.val]! = nodeAddr (toTen r k) := by
  revert k
  fin_cases r <;> decide +kernel

private theorem bankNodalCode (r : Fin 3) :
    ((List.finRange (nSite r)).map (fun i=>nodeAddr (toTen r i)))=(bankNodeIds[r.val]!).toList := by
  fin_cases r <;> decide +kernel

theorem bankNodalList (r : Fin 3) :
    realBankNodes r=(List.finRange (nSite r)).map (siteβ r) := by
  unfold realBankNodes
  rw [←bankNodalCode,List.map_map]
  rfl

def dropβ (r : Fin 3) (k : Fin (nSite r)) := leaveOut (List.finRange (nSite r)) k.val
private theorem indexβ (r : Fin 3) (i : Fin (nSite r)) :
    (dropβ r i).Nodup ∧ (dropβ r i).toFinset=univ.erase i ∧ (dropβ r i).length=nSite r-1 := by
  revert i
  fin_cases r <;> decide +kernel

private theorem dropReal (r : Fin 3) (i : Fin (nSite r)) :
    leaveOut (realBankNodes r) i.val=(dropβ r i).map (siteβ r) := by
  rw [bankNodalList]
  simp [leaveOut,dropβ]

noncomputable def numerβ (r : Fin 3) (i : Fin (nSite r)) : ℝ[X] :=
  ∏ j∈univ.erase i,(X-C (siteβ r j) : ℝ[X])
noncomputable def denomβ (r : Fin 3) (i : Fin (nSite r)) : ℝ :=
  ∏ j∈univ.erase i,(siteβ r i-siteβ r j)

theorem actualCoeffβ (r : Fin 3) (i : Fin (nSite r)) :
    pol (poly arReal (leaveOut (realBankNodes r) i.val))=numerβ r i := by
  rw [poly_as_prod,dropReal,numerβ,←(indexβ r i).2.1,List.prod_toFinset _ (indexβ r i).1]
  simp [List.map_map,Function.comp_def]

theorem actualDenomβ (r : Fin 3) (i : Fin (nSite r)) :
    ev arReal (siteβ r i) (poly arReal (leaveOut (realBankNodes r) i.val))=denomβ r i := by
  rw [ev_is_eval,actualCoeffβ,numerβ,denomβ]
  simp [Polynomial.eval_prod]

theorem actualBasisβ (r : Fin 3) (i : Fin (nSite r)) :
    (denomβ r i)⁻¹ • numerβ r i=Lagrange.basis univ (siteβ r) i := by
  simp only [Polynomial.smul_eq_C_mul,numerβ,denomβ,Lagrange.basis,Lagrange.basisDivisor,
    Finset.prod_mul_distrib]
  simp [←map_prod]

theorem literalMassβ (r : Fin 3) (m : Nat) (hm:1≤m) (hm':m≤(if r.val=0 then 5 else 3))
    (i : Fin (nSite r)) :
    massβ r m i=betaPoly m (nSite r) (Lagrange.basis univ (siteβ r) i) := by
  let n := (bankNodeIds[r.val]!).toList
  let coeff := poly arReal (leaveOut (realBankNodes r) i.val)
  have ni : i.val < 8+r.val := i.isLt
  have h0 : RList (leaveOut (refs (bankNodeIds[r.val]!)) i.val)
      (leaveOut (realBankNodes r) i.val) := by
    simpa [refs,realBankNodes,leaveOut] using dataRep (leaveOut n i.val)
  have hp := polyRep h0
  have h := cardinalAll r.val i.val r.isLt ni
  have s : Represents (some (bankNodeIds[r.val]!)[i.val]!) (siteβ r i) := by
    rw [bankAddr r i]
    exact immediate _
  have ht := evRep s hp
  change RList (cardRefs r.val i.val) coeff at hp
  change Represents (ev arRef (some (bankNodeIds[r.val]!)[i.val]!) (cardRefs r.val i.val))
    (ev arReal (siteβ r i) coeff) at ht
  rw [h.1] at hp ht
  rw [h.2] at ht
  have hz := mul_rep (inv_rep ht) (integralRep m hp)
  change Represents (rootedBetaPool r.val m i.val) _ at hz
  have rr := hz _ (pooledAll r.val m i.val r.isLt hm hm' ni)
  have lc : coeff.length=nSite r := by
    rw [show coeff=poly arReal (leaveOut (realBankNodes r) i.val) from rfl,
      poly_length,dropReal,List.length_map,(indexβ r i).2.2,nSite]
    omega
  change v (wID r.val m i.val)=_
  rw [rr,integralReal,lc]
  rw [show coeff=poly arReal (leaveOut (realBankNodes r) i.val) from rfl,actualDenomβ,actualCoeffβ,
    ←actualBasisβ,map_smul,smul_eq_mul]

theorem polynomialβ (r : Fin 3) (m : Nat) (hm:1≤m) (hm':m≤(if r.val=0 then 5 else 3))
    (P : ℝ[X]) (degree : P.degree < (nSite r:WithBot Nat)) :
    ∑ i,massβ r m i * P.eval (siteβ r i)=betaPoly m (nSite r) P := by
  have hdeg : P.degree < ((univ : Finset (Fin (nSite r))).card:WithBot Nat) := by simpa using degree
  have hp := Lagrange.eq_interpolate (siteDistinct r).injOn hdeg
  conv_rhs=>rw [hp,Lagrange.interpolate_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [literalMassβ r m hm hm' i,←Polynomial.smul_eq_C_mul,map_smul]
  simp [mul_comm]

#print axioms literalMassβ
#print axioms polynomialβ
end ERKPhysical.BetaTables

