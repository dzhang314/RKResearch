module

public import RKCert.ReviewedNative.DIRK11RealSecondMarkTransfer

@[expose] public section

/-! The ordinary square is the only unprovided scalar condition in
this actual second-ghost transfer. The four sample caps are paid. -/
namespace RKResearch.Certified.Graded.DualMoment11.FourSample

open RealInterval.IntegerTrace Polynomial
open scoped Polynomial

private theorem addCap {P Q : ℝ[X]} {k : ℕ} (p : P.natDegree≤k) (q : Q.natDegree≤k) :
    (P+Q).natDegree≤k := (natDegree_add_le _ _).trans (max_le p q)
private theorem subCap {P Q : ℝ[X]} {k : ℕ} (p : P.natDegree≤k) (q : Q.natDegree≤k) :
    (P-Q).natDegree≤k := (natDegree_sub_le _ _).trans (max_le p q)
private theorem cMul (a : ℝ) {P : ℝ[X]} {k : ℕ} (p : P.natDegree≤k) :
    (C a*P).natDegree≤k := (natDegree_C_mul_le _ _).trans p
private theorem cCap (a : ℝ) (k : ℕ) : (C a).natDegree≤k := by simp
private theorem pCap (k : ℕ) : ((X:ℝ[X])^k).natDegree≤k := natDegree_X_pow_le _
private theorem xCap (a : ℝ) (k : ℕ) (h : 1≤k) : (C a*X).natDegree≤k := cMul a (by simpa)
private theorem xMinus : (X-1 : ℝ[X]).natDegree≤1 := subCap (by simp) (by simp)
private theorem cPow (a : ℝ) (k n : ℕ) (h : k≤n) : (C a*X^k).natDegree≤n :=
  cMul a ((pCap k).trans h)

private theorem cubicCap (a b c d : ℝ) : (Contact.cubic a b c d).natDegree≤3 := by
  unfold Contact.cubic
  exact addCap (addCap (addCap (cCap _ _) (xCap _ _ (by decide))) (cPow _ 2 _ (by decide)))
    (cPow _ 3 _ (by decide))

theorem DL_cap (x : Contact.Inputs) : (DL x).natDegree≤1 :=
  addCap (cCap _ _) (xCap _ _ (by decide))

theorem Hmark_cap (x : Contact.Inputs) : (Hmark x).natDegree≤3 := by
  have B1 : (B x).natDegree≤1 := addCap (cCap _ _) (xCap _ _ (by decide))
  have Q2 (a b c : ℝ) : (C a+C b*X+C c*X^2).natDegree≤2 :=
    addCap (addCap (cCap _ _) (xCap _ _ (by decide))) (cPow _ 2 _ (by decide))
  have C2 : (Csource x).natDegree≤2 := Q2 _ _ _
  have K2 : (Ksource x).natDegree≤2 := Q2 _ _ _
  have L3 : (Lambda x).natDegree≤3 := by
    unfold Lambda
    rw [smul_eq_C_mul]
    exact subCap (cubicCap _ _ _ _) (cMul _ (cubicCap _ _ _ _))
  have m1 : (X^2*B x).natDegree≤3 := natDegree_mul_le.trans (Nat.add_le_add (pCap 2) B1)
  have m2 : ((X+C x.r)*Csource x).natDegree≤3 := natDegree_mul_le.trans
    (Nat.add_le_add (addCap (by simp) (cCap _ _)) C2)
  have m3 : (C ((x.r-1)*kappa x)*(X-1)*Ksource x).natDegree≤3 := natDegree_mul_le.trans
    (Nat.add_le_add (cMul _ xMinus) K2)
  exact subCap (addCap (subCap m1 m2) m3) L3

/-- Conditional only on the literal four-sample square and its live
wedge coefficient, all real named second-marker hypotheses are paid. -/
theorem actual_mark_of_square (x : Contact.Inputs) (dom : Contact.Sweep.Domain x)
    (cond : (RootPrefix.PZA x.z x.a).eval x.p=0)
    (first : (RootPrefix.FZAP x.z x.a x.p).eval x.r=0)
    (mark : Contact.value x=0)
    (uδ uF : ℝ) (nonF : uF≠0)
    (sites : Fin 4→ℝ) (distinct : Function.Injective sites)
    (whereSite : ∀ i, sites i=1 ∨ (S x).eval (sites i)=0)
    (square : ∀ i, (polyIn0 x).eval (sites i)*(sites i-x.r)*((DL x).eval (sites i))^2 =
      uδ*(deltaSource x).eval (sites i)+uF*(Wsource x).eval (sites i)) :
    (Hmark x).eval (Contact.secondRootClock x)=0 := by
  let Br := (B x).eval x.r
  let B1 := (B x).eval 1
  let d := Br*uδ+uF*(1-x.r)*oldLambda x
  let v := d*Contact.epsilon x-uF*B1*nu x
  have br : Br≠0 := liveBr x dom
  have b1 : B1≠0 := by dsimp only [B1]; rw [b_at]; exact liveB1 x dom
  have uf : uF*B1/Br≠0 := div_ne_zero (mul_ne_zero nonF b1) br
  apply second_mark_of_span x.r (Contact.secondRootClock x) (d/Br) (uF*B1/Br) (v/Br)
    (DL x) (Contact.Gamma x) (Hmark x) (Contact.barH x)
    (DL_cap x) (cubicCap _ _ _ _) (Hmark_cap x) (cubicCap _ _ _ _) sites distinct
  · intro j
    let u := sites j
    have where' : u=1 ∨ (S x).eval u=0 := whereSite j
    have smp : (modulus x).eval u=0 := by
      rw [modulus_at]
      rcases where' with e | e
      · rw [e,sub_self,zero_mul]
      · rw [e,mul_zero]
    let pg := (polyIn0 x).eval u
    have nonpg : pg≠0 := by
      intro e
      have s := inverse_at_sample x dom u smp
      change (polyIn0 x).eval u=0 at e
      rw [e,zero_mul] at s
      exact zero_ne_one s
    have sq := square j
    change pg*(u-x.r)*((DL x).eval u)^2=uδ*(deltaSource x).eval u+uF*(Wsource x).eval u at sq
    have w := hmark_product x dom cond u where'
    change B1*(Hmark x).eval u*pg =
      Br*(Wsource x).eval u-(1-x.r)*oldLambda x*(deltaSource x).eval u+B1*nu x*(hSource x).eval u at w
    obtain ⟨Hb,Db,_⟩ := bar_reads x dom u smp
    change pg*(Contact.barH x).eval u=(hSource x).eval u at Hb
    change pg*(Contact.barDelta x).eval u=(deltaSource x).eval u at Db
    have de : (deltaSource x).eval u=pg*(Contact.Gamma x).eval u+
          Contact.epsilon x*(hSource x).eval u := by
      rw [Contact.gamma_eval,mul_sub,Db,show pg*(Contact.epsilon x*(Contact.barH x).eval u)=
        Contact.epsilon x*(pg*(Contact.barH x).eval u) by ring,Hb]
      ring
    have e : Br*((u-x.r)*((DL x).eval u)^2) =
        d*(Contact.Gamma x).eval u+(uF*B1)*(Hmark x).eval u+v*(Contact.barH x).eval u := by
      apply (mul_right_cancel₀ nonpg : _)
      calc
        _ = Br*(pg*(u-x.r)*((DL x).eval u)^2) := by ring
        _ = Br*(uδ*(deltaSource x).eval u+uF*(Wsource x).eval u) := by rw [sq]
        _ = uF*(B1*(Hmark x).eval u*pg)+d*(deltaSource x).eval u-
              uF*B1*nu x*(hSource x).eval u := by rw [w]; dsimp [d]; ring
        _ = _ := by rw [de,←Hb]; dsimp [v]; ring
    change (u-x.r)*((DL x).eval u)^2=
      (d/Br)*(Contact.Gamma x).eval u+(uF*B1/Br)*(Hmark x).eval u+(v/Br)*(Contact.barH x).eval u
    apply (mul_left_cancel₀ br : _)
    rw [e]
    have divs (a : ℝ) : Br*(a/Br)=a := by rw [mul_comm,div_mul_cancel₀ _ br]
    calc
      _ = (Br*(d/Br))*(Contact.Gamma x).eval u+
          (Br*(uF*B1/Br))*(Hmark x).eval u+(Br*(v/Br))*(Contact.barH x).eval u := by rw [divs,divs,divs]
      _ = _ := by ring
  · exact Contact.Sweep.gamma_at_r dom
  · exact (Contact.signal_eq x).symm.trans mark
  · exact hmark_r x dom first
  · exact secondClock_DL x dom
  · exact (Contact.Sweep.barH_positive dom).ne'
  · exact uf

end RKResearch.Certified.Graded.DualMoment11.FourSample

#print axioms RKResearch.Certified.Graded.DualMoment11.FourSample.actual_mark_of_square
