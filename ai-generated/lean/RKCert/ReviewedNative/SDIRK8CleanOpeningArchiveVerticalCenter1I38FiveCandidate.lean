module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ScaledCandidate
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1RawRowCutoffFive
public import RKCert.ReviewedNative.ValuationFiniteImplicitJet
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38Candidate
import all RKCert.ReviewedNative.PolynomialFourColumnGuard
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! The same actual diagonal witness needs only five gate
coefficients when the literal ordinary words each carry X².
The rear scale and true gate derivative stay separate. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open Polynomial _root_.RKResearch.Certified.ValuationFiniteJet
open _root_.RKResearch.Certified.PolynomialFourColumnGuard (shift_sq)
open VerticalCenter1Model (centerOneCubic)
open VerticalCenter2Model (rawGate raw_gate_map rawGatePoly raw_gate_poly_eval raw_gate_poly_map)
open VerticalHistorical (historicalInternalMinor historical_internal_minor_map historicalInternalRow
  historical_internal_row_map historical_internal_row_words_Xsq historicalOrdinaryE historicalOrdinaryO
  historicalSixPairs)
open Moment.PrincipalPower

variable {R : Type*} [CommRing R]

theorem center_one_scaled_candidate_diagonal_close_at [IsLocalRing R] (g u v a d w : R) (G : R[X]) (n : ℕ)
    (g₀ : G.coeff 0=a) (same : IsLocalRing.residue R g=IsLocalRing.residue R a)
    (small : IsLocalRing.residue R (v-1)=0) (actual : rawGate g u v=0)
    (liveDeriv : IsUnit ((rawGatePoly u (1:R)).derivative.eval a)) (inverse : w*d=1)
    (fit : (X:R[X])^n∣rawGate G (C u) (C (1:R)+C (d^2)*X)) :
    Near (w^2*(v-1)) n g (G.eval (w^2*(v-1))) := by
  let ρ:=IsLocalRing.residue R
  let τ:=w^2*(v-1)
  let V:=C (1:R)+C (d^2)*X
  let S:=rawGatePoly u v
  have back : V.eval τ=v := candidate_rear_read d w v inverse
  have tz : ρ τ=0 := by
    change IsLocalRing.residue R (w^2*(v-1))=0
    rw [map_mul,small,mul_zero]
  have zg : ρ (G.eval τ)=ρ a := by
    rw [←eval_map_apply,tz,←coeff_zero_eq_eval_zero,coeff_map,g₀]
  have vz : ρ v=1 := by
    change ρ (v-1)=0 at small
    rw [map_sub,map_one] at small
    exact sub_eq_zero.mp small
  have reduce : S.map ρ=(rawGatePoly u (1:R)).map ρ := by
    simp only [S,raw_gate_poly_map,vz,map_one]
  have tangent : ρ (S.derivative.eval (G.eval τ))=ρ ((rawGatePoly u (1:R)).derivative.eval a) := by
    rw [←eval_map_apply,←derivative_map,reduce,zg,derivative_map,eval_map_apply]
  have live : ρ (S.derivative.eval (G.eval τ))≠0 := by
    rw [tangent]
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr liveDeriv
  have root : S.eval g=0 := by
    change (rawGatePoly u v).eval g=0
    rw [raw_gate_poly_eval]
    exact actual
  have approx : τ^n∣S.eval (G.eval τ) := by
    have e := map_dvd (evalRingHom τ) (show (X:R[X])^n∣rawGate G (C u) V from fit)
    change τ^n∣(rawGatePoly u v).eval (G.eval τ)
    rw [raw_gate_poly_eval]
    simpa only [map_pow,raw_gate_map,coe_evalRingHom,eval_C,eval_X,back] using e
  exact implicit_root_close S g (G.eval τ) τ n (same.trans zg.symm) live root approx

noncomputable def centerOneCandidateStripE (u d : R) (G : R[X]) (i : Fin 3) : R[X] :=
  let V:=C (1:R)+C (d^2)*X
  let q (j : Fin 4):=(centerOneRawReducedQ G (C u) V j).divX.divX
  historicalOrdinaryE G V (historicalSixPairs G (C u) V q) i

noncomputable def centerOneCandidateStripO (u d : R) (G : R[X]) (i : Fin 3) : R[X] :=
  let V:=C (1:R)+C (d^2)*X
  let q (j : Fin 4):=(centerOneRawReducedQ G (C u) V j).divX.divX
  historicalOrdinaryO G V (historicalSixPairs G (C u) V q) i

/-- The source-level fitting goal is at degrees 0 through 6 of
the literal stripped minor, not a quotient of a numerical tape. -/
theorem center_one_scaled_candidate_five_raw_head [IsDomain R] [CharZero R] [IsLocalRing R]
    (g u v a d w h : R) (G : R[X]) (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0)
    (same : IsLocalRing.residue R g=IsLocalRing.residue R a)
    (small : IsLocalRing.residue R (v-1)=0) (actual : rawGate g u v=0)
    (liveDeriv : IsUnit ((rawGatePoly u (1:R)).derivative.eval a)) (inverse : w*d=1)
    (g₀ : G.coeff 0=a)
    (g₁ : G.coeff 1=a^2*d^2)
    (fit : (X:R[X])^5∣rawGate G (C u) (C (1:R)+C (d^2)*X))
    (e : ∀i,(X:R[X])^2∣centerOneCandidateStripE u d G i)
    (o : ∀i,(X:R[X])^2∣centerOneCandidateStripO u d G i)
    (head : (X:R[X])^7∣
      centerOneStrippedMinorPath u d G-C h*X^6) :
    Near (w^2*(v-1)) 39 (centerOneRawInternal g u v) ((w^2*(v-1))^38*h) := by
  let τ:=w^2*(v-1)
  let V:=C (1:R)+C (d^2)*X
  let Q:=centerOneRawReducedQ G (C u) V
  let Rhat (i : Fin 4):=(Q i).divX.divX
  let P:=centerOneStrippedMinorPath u d G
  have v₀ : V.coeff 0=1 := by
    simp only [V,coeff_add,coeff_C_zero,coeff_C_mul,coeff_X_zero,mul_zero,add_zero]
  have v₁ : V.coeff 1=d^2 := by
    simp only [V,coeff_add,coeff_C_succ,coeff_C_mul,coeff_X_one,zero_add,mul_one]
  have tan : G.coeff 1=a^2*V.coeff 1 := by rw [v₁]; exact g₁
  have qp (i : Fin 4) : Q i=(X:R[X])^2*Rhat i :=
    shift_sq _ (center_one_raw_reduced_q_first_path_Xsq u a G V clean cubic g₀ v₀ tan i)
  have back : V.eval τ=v := candidate_rear_read d w v inverse
  have qhat (i : Fin 4) : centerOneRawReducedQ (G.eval τ) u v i=τ^2*(Rhat i).eval τ := by
    have e:=center_one_raw_reduced_q_map (evalRingHom τ) G (C u) V i
    have l : (Q i).eval τ=centerOneRawReducedQ (G.eval τ) u v i := by
      change (Q i).eval τ=centerOneRawReducedQ (G.eval τ) ((C u).eval τ) (V.eval τ) i at e
      rw [eval_C,back] at e
      exact e
    rw [←l,qp i,eval_mul,eval_pow,eval_X]
  have phat : P.eval τ=historicalInternalMinor (G.eval τ) u v (fun i=>(Rhat i).eval τ) := by
    have e:=historical_internal_minor_map (evalRingHom τ) G (C u) V Rhat
    change P.eval τ=historicalInternalMinor (G.eval τ) ((C u).eval τ) (V.eval τ)
      (fun i=>(Rhat i).eval τ) at e
    rw [eval_C,back] at e
    exact e
  have rowHat (i j : Fin 3) : τ^2∣historicalInternalRow (G.eval τ) u v (fun k=>(Rhat k).eval τ) i j := by
    have power := historical_internal_row_words_Xsq G (C u) V Rhat i j (e i) (o i)
    have read := historical_internal_row_map (evalRingHom τ) G (C u) V Rhat i j
    change (historicalInternalRow G (C u) V Rhat i j).eval τ=
      historicalInternalRow (G.eval τ) ((C u).eval τ) (V.eval τ)
        (fun k=>(Rhat k).eval τ) i j at read
    rw [eval_C,back] at read
    have mapped := map_dvd (evalRingHom τ) power
    simpa only [map_pow,coe_evalRingHom,eval_X,read] using mapped
  have first:=center_one_scaled_candidate_diagonal_close_at g u v a d w G 5 g₀ same small actual
    liveDeriv inverse fit
  have prox:=center_one_raw_internal_near39_from_five τ g (G.eval τ) u v
    (fun i=>(Rhat i).eval τ) first qhat rowHat
  rw [←phat] at prox
  have hd : τ^7∣P.eval τ-h*τ^6 := by
    have e:=map_dvd (evalRingHom τ) (show (X:R[X])^7∣P-C h*X^6 from head)
    simpa only [map_pow,coe_evalRingHom,eval_X,eval_sub,eval_mul,eval_C,eval_pow] using e
  have hprox : Near τ 39 (τ^32*P.eval τ) (τ^38*h) := by
    obtain ⟨k,hk⟩:=hd
    exact ⟨k,by linear_combination τ^32*hk⟩
  exact near_trans prox hprox

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
