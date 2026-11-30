module
public import SDIRKSevenSingularSquareMap
public import SDIRKSevenSingularClockActual
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch RKResearch.Certified.Graded.SDIRKSeven.Border
open RKResearch.Certified.Graded.SDIRKSeven.FractionFreeSquare
open scoped BigOperators Polynomial

noncomputable section
variable {K : Type} [Field K] [CharZero K]
local instance : Arithmetic K := ringArith K
set_option linter.unusedSectionVars false

theorem singularTapeBeta_read (front : Bool) (z u v : K) :
    let h : Fin 3→K := if front then ghostBank false u else simpleZBank
    let k : Fin 3→K := ghostBank false v
    singularTapeScale front z u v=singularModelScale front z u v ∧
      ghostBeta z h (ghostAdvance k) 1=120960*causalL z (causalPhaseCoeffs u front) (arithmeticCoeffs v) ∧
      ghostBeta z (ghostAdvance h) k 1=120960*causalM z (causalPhaseCoeffs u front) (arithmeticCoeffs v) := by
  intro h k
  let f := ringProgram (RingHom.id K)
  let H := causalPhaseCoeffs u front
  let B := arithmeticCoeffs v
  have hf (i : Fin 3) : h i=2*H i := simpleFrontBank_read f front u i
  have hb (i : Fin 3) : k i=2*B i := by
    have e := ghostBank_read f false v i
    change f.f (ghostBank false v i)=2*arithmeticCoeffs v i
    simpa only [show f.f v=v from rfl,ghostBankScale,ghostBankGap,Bool.false_eq_true,↓reduceIte] using e
  have ha (i : Fin 4) : ghostAdvance h i=12*causalAdvance H i := by
    have e := ghostAdvance_read f h i
    change ghostAdvance h i=6*causalAdvance h i at e
    rw [e,show h=(fun j=>2*H j) from funext hf,causalAdvance_scale]
    ring
  have ba (i : Fin 4) : ghostAdvance k i=12*causalAdvance B i := by
    have e := ghostAdvance_read f k i
    change ghostAdvance k i=6*causalAdvance k i at e
    rw [e,show k=(fun j=>2*B j) from funext hb,causalAdvance_scale]
    ring
  have aux (j : Nat) (hj : j<3) :
      ghostBeta z h (ghostAdvance k) j=120960*betaCross z H (causalAdvance B) j := by
    have r := ghostBeta_read f (by decide) (by decide) z h (ghostAdvance k) j hj
    change ghostBeta z h (ghostAdvance k) j=5040*betaCross z h (ghostAdvance k) j at r
    rw [r,show h=(fun j=>2*H j) from funext hf,
      show ghostAdvance k=(fun j=>12*causalAdvance B j) from funext ba,betaCross_scale]
    ring
  refine ⟨aux 0 (by decide),aux 1 (by decide),?_⟩
  have r := ghostBeta_read f (by decide) (by decide) z (ghostAdvance h) k 1 (by decide)
  change ghostBeta z (ghostAdvance h) k 1=5040*betaCross z (ghostAdvance h) k 1 at r
  rw [r,show ghostAdvance h=(fun j=>12*causalAdvance H j) from funext ha,
    show k=(fun j=>2*B j) from funext hb,betaCross_scale]
  change 5040*(12*2*betaCross z (causalAdvance H) B 1)=120960*betaCross z (causalAdvance H) B 1
  ring

theorem singularTapeNodes_read (front : Bool) (z u v : K) :
    singularTapeNodes front z u v=singularModelClocks front z u v := by
  obtain ⟨t,l,m⟩ := singularTapeBeta_read front z u v
  funext i
  fin_cases i
  · change singularTapeScale front z u v*(numR 1+u)=singularModelScale front z u v*(1+u)
    rw [t]; simp [singularModelClocks,native_num,subR,sub_eq_add_neg]
  · change singularTapeScale front z u v*(if front then numR 1+numR 2*u else numR 3 ⊖ u)=_
    rw [t]; cases front <;> simp [singularModelClocks,subR,sub_eq_add_neg]
  · change z*ghostBeta z (if front then ghostBank false u else simpleZBank)
        (ghostAdvance (ghostBank false v)) 1=_
    rw [l]; rfl
  · change z*ghostBeta z (ghostAdvance (if front then ghostBank false u else simpleZBank))
        (ghostBank false v) 1=_
    rw [m]; rfl
  · change singularTapeScale front z u v*(z ⊖ numR 1 ⊖ numR 2*v)=_
    rw [t]; simp [singularModelClocks,native_num,subR,sub_eq_add_neg]
  · change singularTapeScale front z u v*(z ⊖ numR 1 ⊖ v)=_
    rw [t]; simp [singularModelClocks,native_num,subR,sub_eq_add_neg]
  · change singularTapeScale front z u v*(z ⊖ numR 1)=_
    rw [t]; simp [singularModelClocks,native_num,subR,sub_eq_add_neg]

theorem singularPeerCut_finset (i : Fin 7) :
    (singularPeerCut i).toFinset=Finset.univ.erase i := by
  fin_cases i <;> decide

theorem singularPeerCut_nodup (i : Fin 7) : (singularPeerCut i).Nodup :=
  (show singularPeers.Nodup by decide).erase i

theorem singularProd_read (a : List K) : singularProd a=a.prod := by
  induction a with
  | nil => simp [singularProd]
  | cons c a ih =>
    change c*singularProd a=c*a.prod
    rw [ih]

theorem singularTapeD_read (X : Fin 7→K) (i : Fin 7) :
    singularTapeD X i=clockDen X i := by
  unfold singularTapeD clockDen
  rw [singularProd_read,←List.prod_toFinset _ (singularPeerCut_nodup i),singularPeerCut_finset]
  simp only [subR,sub_eq_add_neg]

theorem singularTapeW_read (H : K) (X : Fin 7→K) (i : Fin 7) :
    singularTapeW H X i=420*clockCardinal H X i := by
  let f := ringProgram (RingHom.id K)
  have e := fixedMeanSix_read f H ((singularPeerCut i).map X)
  have g : ((((singularPeerCut i).map X).map
      (fun a => (Polynomial.X:K[X])-Polynomial.C a)).prod)=omittedClockPoly X i := by
    rw [List.map_map,←List.prod_toFinset _ (singularPeerCut_nodup i),singularPeerCut_finset]
    rfl
  change fixedMeanSix H ((singularPeerCut i).map X)=_
  change fixedMeanSix H ((singularPeerCut i).map X)=420*∑ j : Fin 7,
    ((((singularPeerCut i).map X).map (fun a=>(Polynomial.X:K[X])-Polynomial.C a)).prod).coeff j.val*
      (H^j.val/(j.val+1:K)) at e
  rw [g] at e
  exact e

theorem singularTapeK_read (v : K) : singularTapeK v=arithmeticKappa v := by
  simp only [singularTapeK,subR,native_num,arithmeticKappa,sub_eq_add_neg]
  norm_num
  ring

theorem singularTapePhi₂_read (front : Bool) (u : K) :
    singularTapePhi₂ u=2*singularModelPhi front u 0 := by
  simp [singularTapePhi₂,singularModelPhi]

theorem singularTapePhi₃_read (front : Bool) (u : K) :
    singularTapePhi₃ front u=2*singularModelPhi front u 1 := by
  cases front <;> simp [singularTapePhi₃,singularModelPhi,subR,sub_eq_add_neg] <;> ring

theorem singularGuardTape_read (front : Bool) (z u v : K) :
    let t := singularModelScale front z u v
    let X := singularModelClocks front z u v
    singularGuardTape front z u v=t*arithmeticKappa v*
        ∏ i : Fin 7, (420:K)*clockCardinal (z*t) X i := by
  intro t X
  unfold singularGuardTape
  simp only [singularCache_eq]
  rw [(singularTapeBeta_read front z u v).1,singularTapeNodes_read,singularTapeK_read,
    singularProd_read,←List.prod_toFinset _ (show singularPeers.Nodup by decide),
    show singularPeers.toFinset=(Finset.univ:Finset (Fin 7)) by decide]
  simp_rw [singularTapeW_read]
  rfl

theorem singularSquareBody_read (X W : Fin 7→K) (k p q : K) :
    let R := singularTapeR X W k
    let φ := fun i : Fin 7=>if i=0 then p else if i=1 then q else 0
    singularSquareBody X W k p q=squareGate X (clockDen X) W φ R 0 1 := by
  intro R φ
  have gs := ghostSum_read (ringProgram (RingHom.id K))
    (singularPeers.map (fun i=>(R i⇈2)*(singularTapeM X W R p q i⇈2)*
      singularProd ((singularPeerCut i).map (fun j=>singularTapeD X j*W j))))
  rw [show (ringProgram (RingHom.id K)).f=id from rfl,List.map_id] at gs
  have steps : singularSquareBody X W k p q=ghostSum (singularPeers.map (fun i=>
      (R i⇈2)*(singularTapeM X W R p q i⇈2)*
      singularProd ((singularPeerCut i).map (fun j=>singularTapeD X j*W j)))) := by
    simp only [singularSquareBody,singularCache_eq,R]
  rw [←steps] at gs
  simp only [id_eq] at gs
  rw [gs]
  rw [←List.sum_toFinset _ (show singularPeers.Nodup by decide),
    show singularPeers.toFinset=(Finset.univ:Finset (Fin 7)) by decide]
  apply Finset.sum_congr rfl
  intro i _
  change (R i⇈2)*(singularTapeM X W R p q i⇈2)*
    singularProd ((singularPeerCut i).map (fun j=>singularTapeD X j*W j))=
    R i^2*(headNumerator X W φ R 0 1 i)^2*
      ∏ j∈Finset.univ.erase i,clockDen X j*W j
  rw [native_pow,native_pow,singularProd_read,←List.prod_toFinset _ (singularPeerCut_nodup i),
    singularPeerCut_finset]
  simp_rw [singularTapeD_read]
  simp [headNumerator,singularTapeM,φ,subR,sub_eq_add_neg]

theorem singularGateTape_read (front : Bool) (z u v : K) :
    let t := singularModelScale front z u v
    let X := singularModelClocks front z u v
    let W := clockCardinal (z*t) X
    let φ := singularModelPhi front u
    let R := singularModelR z v t X
    singularGateTape front z u v=(4*420^12:K)*squareGate X (clockDen X) W φ R 0 1 := by
  intro t X W φ R
  have rr (i : Fin 7) : singularTapeR X (fun j=>420*W j) (arithmeticKappa v) i=420*R i := by
    simp only [singularTapeR,R,singularModelR,subR,sub_eq_add_neg]
    ring
  unfold singularGateTape
  simp only [singularCache_eq]
  rw [(singularTapeBeta_read front z u v).1,singularTapeNodes_read,singularTapeK_read,
    singularTapePhi₂_read front,singularTapePhi₃_read,singularSquareBody_read]
  change squareGate X (clockDen X) (singularTapeW (z*t) X)
      (fun i=>if i=0 then 2*φ 0 else if i=1 then 2*φ 1 else 0)
      (singularTapeR X (singularTapeW (z*t) X) (arithmeticKappa v)) 0 1=_
  have ww : singularTapeW (z*t) X=fun j=>420*W j := funext (singularTapeW_read _ _)
  rw [ww,show singularTapeR X (fun j=>420*W j) (arithmeticKappa v)=fun i=>420*R i from funext rr]
  unfold squareGate
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have mm : headNumerator X (fun j=>420*W j)
      (fun i=>if i=0 then 2*φ 0 else if i=1 then 2*φ 1 else 0)
      (fun i=>420*R i) 0 1 i=2*420^2*headNumerator X W φ R 0 1 i := by
    simp only [headNumerator,ite_true,show (1:Fin 7)≠0 from by decide,ite_false]
    ring
  have pp : (∏ j ∈ (Finset.univ:Finset (Fin 7)).erase i,clockDen X j*(420*W j))=
      (420:K)^6*(∏ j ∈ Finset.univ.erase i,clockDen X j*W j) := by
    simp_rw [mul_left_comm (clockDen X _) (420:K)]
    rw [Finset.prod_mul_distrib,Finset.prod_const]
    simp
  rw [mm,pp]
  ring

#print axioms singularGuardTape_read
#print axioms singularGateTape_read
end
end RKResearch.Certified.MixedResidue.AAFour
end
