module

public import RKCert.ReviewedNative.DIRK11RealSecondMarkProduct

@[expose] public section

/-! Four actual sample values determine the cubic span used to
finish the second real ghost surplus. -/
namespace RKResearch.Certified.Graded.DualMoment11.FourSample

open RealInterval.IntegerTrace Polynomial
open scoped Polynomial

theorem cubic_four_points (P Q : ℝ[X]) (p : P.natDegree≤3) (q : Q.natDegree≤3)
    (nodes : Fin 4→ℝ) (inj : Function.Injective nodes)
    (vals : ∀ i, P.eval (nodes i)=Q.eval (nodes i)) : P=Q := by
  classical
  by_contra ne
  have nz : P-Q≠0 := sub_ne_zero.mpr ne
  let U := Finset.univ.image nodes
  have hcard : U.card=4 := by
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
  have subset : U⊆(P-Q).roots.toFinset := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots nz).2
    change (P-Q).eval (nodes j)=0
    rw [eval_sub,vals,sub_self]
  have hit : U.card≤(P-Q).natDegree :=
    (Finset.card_le_card subset).trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
  have hdeg : (P-Q).natDegree≤3 := (natDegree_sub_le _ _).trans (max_le p q)
  omega

private theorem natDegree_scale (a : ℝ) (P : ℝ[X]) (cap : ℕ) (h : P.natDegree≤cap) :
    (C a*P).natDegree≤cap := (natDegree_C_mul_le _ _).trans h

/-- Once the actual four sample equations are known, the cubic span
is literal. After eliminating its auxiliary first-root coefficient,
the second mark vanishes because the traced linear quotient is zero
there. -/
theorem second_mark_of_span (r s d u v : ℝ) (D Γ H A : ℝ[X])
    (cd : D.natDegree≤1) (cg : Γ.natDegree≤3) (ch : H.natDegree≤3) (ca : A.natDegree≤3)
    (sites : Fin 4→ℝ) (distinct : Function.Injective sites)
    (sample : ∀ j, (sites j-r)*(D.eval (sites j))^2 =
      d*Γ.eval (sites j)+u*H.eval (sites j)+v*A.eval (sites j))
    (gr : Γ.eval r=0) (gs : Γ.eval s=0) (hr : H.eval r=0) (ds : D.eval s=0)
    (ar : A.eval r≠0) (ul : u≠0) :
    H.eval s=0 := by
  let P : ℝ[X] := (X-C r)*D^2
  let Q : ℝ[X] := C d*Γ + C u*H + C v*A
  have cP : P.natDegree≤3 := by
    unfold P
    have d2 : (D^2).natDegree≤2 := by rw [natDegree_pow]; omega
    exact natDegree_mul_le.trans (by rw [natDegree_X_sub_C]; omega)
  have c0 : (C d*Γ+C u*H).natDegree≤3 :=
    (natDegree_add_le _ _).trans (max_le (natDegree_scale d Γ 3 cg) (natDegree_scale u H 3 ch))
  have cQ : Q.natDegree≤3 :=
    (natDegree_add_le _ _).trans (max_le c0 (natDegree_scale v A 3 ca))
  have e : P=Q := cubic_four_points P Q cP cQ sites distinct (fun j => by
    simpa only [P,Q,eval_add,eval_mul,eval_pow,eval_sub,eval_X,eval_C] using sample j)
  have hEval (z : ℝ) : (z-r)*(D.eval z)^2=d*Γ.eval z+u*H.eval z+v*A.eval z := by
    have h := congrArg (Polynomial.eval z) e
    simpa only [P,Q,eval_add,eval_mul,eval_pow,eval_sub,eval_X,eval_C] using h
  exact OldGhost.transfer_second_marker r s (D.eval r) (D.eval s)
    (Γ.eval r) (Γ.eval s) (H.eval r) (H.eval s) (A.eval r) (A.eval s) d u v
    (hEval r) (hEval s) gr gs hr ds ar ul

theorem hmark_r (x : Contact.Inputs) (d : Contact.Sweep.Domain x)
    (first : (RootPrefix.FZAP x.z x.a x.p).eval x.r=0) : (Hmark x).eval x.r=0 := by
  let q := kappa x*(Ksource x).eval x.r
  let a := (B x).eval x.r-q
  have e : a+q=(B x).eval x.r := by dsimp [a]; ring
  obtain ⟨f,g⟩ := first_V_surplus x d first a e
  change a*x.r+q=x.r*(B x).eval x.r-(Csource x).eval x.r at f
  change a*x.r^2+q=(Lambda x).eval x.r at g
  have cr : (Csource x).eval x.r=(x.r-1)*q := by unfold a at f; linarith only [f]
  simp only [Hmark,eval_sub,eval_add,eval_mul,eval_pow,eval_X,eval_C,eval_one]
  rw [cr,←g]
  dsimp [a,q]
  ring

end RKResearch.Certified.Graded.DualMoment11.FourSample

#print axioms RKResearch.Certified.Graded.DualMoment11.FourSample.second_mark_of_span
#print axioms RKResearch.Certified.Graded.DualMoment11.FourSample.hmark_r
