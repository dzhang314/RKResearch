
module

public import SigmaScalarCode
public import SigmaRough

@[expose] public section

namespace ERKPhysical.BetaTables
open Cards ClockMesh NativeScalar FinalQuadratic HeadBasis Donor Polynomial Finset
open ERK11CloneLagrange ERKEndpoint
open scoped Matrix
set_option maxRecDepth 20000
set_option maxHeartbeats 160000

noncomputable def sigmaSite (i : Fin 6) : ℝ := v sigmaNods[i.val]!
noncomputable def sigmaU : ℝ := sigma 12

theorem sigmaSiteDistinct : Function.Injective sigmaSite := by
  intro i j he
  let t (k : Fin 6) : Fin 10 := ⟨k.val,by have := k.isLt; omega⟩
  have h (k : Fin 6) : sigmaNods[k.val]! =nodeAddr (t k) := by revert k; decide +kernel
  have e : node (t i)=node (t j) := by simpa only [sigmaSite,h,node] using he
  exact Fin.ext (congrArg (fun k:Fin 10=>k.val) (distinct_nodes e))

private theorem exactLiteral (a : Int) : Represents (arRef.lit a 1) (a:ℝ) := by
  have e := literal_rep a 1
  simpa only [arRef,Nat.cast_one,div_one] using e

private theorem source2Real : Represents source2Ref roughClock := by
  change Represents (arRef.mul (arRef.lit 2 1) (some scaleAddr)) (2*v scaleAddr)
  have v2 : Represents (arRef.lit 2 1) (2:ℝ) := by simpa using exactLiteral 2
  exact mul_rep v2 (immediate _)

private theorem sigmaAmpReal :
    Represents sigmaAmpRef ((3*Gpoly.eval roughClock-1)/v 6) := by
  have p := evRep source2Real (dataRep gIds)
  rw [ev_is_eval] at p
  have v3 : Represents (arRef.lit 3 1) (3:ℝ) := by simpa using exactLiteral 3
  have v1 : Represents (arRef.lit 1 1) (1:ℝ) := by simpa using exactLiteral 1
  exact divRep (subRep (mul_rep v3 p) v1) (immediate 6)

theorem actualSigmaU : sigmaU=(3*Gpoly.eval roughClock-1)/v 6 :=
  sigmaAmpReal _ sigmaAmpReg

private theorem sigIds :
    (List.finRange 6).map (fun i=>sigmaNods[i.val]!)=sigmaNods := by decide +kernel
private theorem listSigma : sigmaNods.map v=(List.finRange 6).map sigmaSite := by
  rw [←sigIds,List.map_map]
  rfl

private def sigmaDrop (i : Fin 6) := leaveOut (List.finRange 6) i.val
private theorem sigmaListIndexes :
    ∀ i:Fin 6,(sigmaDrop i).Nodup ∧ (sigmaDrop i).toFinset=univ.erase i := by decide +kernel

private theorem sigmaRootProd (i : Fin 6) :
    pol (poly arReal (leaveOut (sigmaNods.map v) i.val))=rootProd univ sigmaSite i := by
  have u : leaveOut (sigmaNods.map v) i.val=(sigmaDrop i).map sigmaSite := by
    rw [listSigma]
    simp [leaveOut,sigmaDrop]
  rw [poly_as_prod,u,rootProd,←(sigmaListIndexes i).2,List.prod_toFinset _ (sigmaListIndexes i).1]
  simp [List.map_map,Function.comp_def]

private theorem sigmaDenom (i : Fin 6) :
    ev arReal (sigmaSite i) (poly arReal (leaveOut (sigmaNods.map v) i.val))=den univ sigmaSite i := by
  rw [ev_is_eval,sigmaRootProd,rootProd,den]
  simp [Polynomial.eval_prod]

theorem actualSigmaTap (i : Fin 6) :
    sigma (atStage (sigmaPhy i.val))=
      -3*lag univ sigmaSite roughClock i-sigmaU*lag univ sigmaSite (v 3) i := by
  have j : sigmaPhy i.val<14 := by have := i.isLt; unfold sigmaPhy; split <;> omega
  have pos : (atStage (sigmaPhy i.val)).val=sigmaPhy i.val := Nat.mod_eq_of_lt (by omega)
  have sc : sigma (atStage (sigmaPhy i.val))=v sigmaIds[sigmaPhy i.val]! := by
    simp only [sigma,oldRead,sgRaw,pos,ite_eq_left j]
  have g0 : RList (leaveOut (sigmaNods.map some) i.val)
      (leaveOut (sigmaNods.map v) i.val) := by
    simpa [leaveOut] using dataRep (leaveOut sigmaNods i.val)
  have p := polyRep g0
  have he := evRep source2Real p
  have hu := evRep (immediate 3) p
  have hd := evRep (immediate (sigmaNods[i.val]!)) p
  change Represents _ (ev arReal (sigmaSite i) (poly arReal (leaveOut (sigmaNods.map v) i.val))) at hd
  rw [ev_is_eval,sigmaRootProd] at he hu
  rw [sigmaDenom] at hd
  have v3 : Represents (arRef.lit 3 1) (3:ℝ) := by simpa using exactLiteral 3
  have amp : Represents sigmaAmpRef sigmaU := by rw [actualSigmaU]; exact sigmaAmpReal
  have q := mul_rep (neg_rep (inv_rep hd)) (add_rep (mul_rep v3 he) (mul_rep amp hu))
  change Represents (sigmaScalarRef i.val) _ at q
  rw [sc,q _ (sigmaMoment i.val i.isLt),lag,lag]
  ring

theorem sigmaPure (P : ℝ[X]) (hP:P.degree<6) :
    (∑ i:Fin 6,sigma (atStage (sigmaPhy i.val))*P.eval (sigmaSite i))=
      -3*P.eval roughClock-sigmaU*P.eval (v 3) := by
  simp_rw [actualSigmaTap]
  have q (x : ℝ) :
      (∑ i:Fin 6,lag univ sigmaSite x i*P.eval (sigmaSite i))=P.eval x :=
    ERK11CloneLagrange.reproduces univ sigmaSite x sigmaSiteDistinct.injOn P
      (by simpa using hP)
  rw [←q roughClock,←q (v 3),Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

#print axioms actualSigmaTap
#print axioms sigmaPure
end ERKPhysical.BetaTables

