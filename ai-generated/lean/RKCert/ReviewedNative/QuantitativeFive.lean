module
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
@[expose] public section
namespace RKResearch.Certified.QuantitativeFive
set_option maxHeartbeats 2000000
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Final estimate, with the two terminal clock errors measured
without dividing by either a small clock or a small stage entry. -/
theorem path_bound {u U k w J D W δ : K}
    (hδ : 0 ≤ δ) (hW : 1 ≤ W)
    (hu : 1/240 ≤ W* |u|)
    (hD : |D| ≤ W) (hDu : |D*u| ≤ W)
    (hU : |U-u| ≤ 10*δ*(1+ |u|))
    (hk : |(1-k)*U| ≤ 12*δ*(1+ |u|))
    (hw : |w*U-u| ≤ 18*δ*(1+ |u|))
    (hJ : |J-1/30| ≤ δ/30)
    (hsmall : δ ≤ 1/2)
    (hid : J-w/24 = (k-w)*D*u) :
    1/67440 ≤ δ*W := by
  let η := δ*(1+ |u|)
  have hη : 0≤η := by dsimp [η]; positivity
  have hn : 0≤W := by linarith
  have ha : 0< |u| := by
    by_contra! h
    have : |u| = 0 := le_antisymm h (abs_nonneg _)
    rw [this,mul_zero] at hu
    norm_num at hu
  have hU' : |U| ≤ 6*(1+ |u|) := by
    calc
      |U| = |(U-u)+u| := by ring_nf
      _ ≤ |U-u| + |u| := abs_add_le _ _
      _ ≤ 10*δ*(1+ |u|)+ |u| := by linarith
      _ ≤ _ := by nlinarith [mul_nonneg (show 0≤1/2-δ by linarith) (show 0≤1+ |u| by positivity)]
  have hJ' : |(J-1/30)*U| ≤ η/5 := by
    rw [abs_mul]
    calc
      |J-1/30| * |U| ≤ (δ/30)*(6*(1+ |u|)) :=
        mul_le_mul hJ hU' (abs_nonneg _) (by positivity)
      _ = η/5 := by dsimp [η]; ring
  have h1 : |(1-w)*U| ≤ 28*η := by
    calc
      |(1-w)*U| = |(U-u)-(w*U-u)| := by ring_nf
      _ ≤ |U-u| + |w*U-u| := abs_sub _ _
      _ ≤ 28*η := by dsimp [η]; linarith
  have h2 : |(k-w)*U| ≤ 40*η := by
    calc
      |(k-w)*U| = |(1-w)*U-(1-k)*U| := by ring_nf
      _ ≤ |(1-w)*U| + |(1-k)*U| := abs_sub _ _
      _ ≤ 40*η := by dsimp [η] at *; linarith
  have h3 : |(J-w/24)*U+u/120| ≤ 2*η := by
    calc
      |(J-w/24)*U+u/120| =
          |(J-1/30)*U+(U-u)/30-(w*U-u)/24| := by ring_nf
      _ ≤ |(J-1/30)*U+(U-u)/30| + |(w*U-u)/24| := abs_sub _ _
      _ ≤ |(J-1/30)*U| + |(U-u)/30| + |(w*U-u)/24| := by
        linarith [abs_add_le ((J-1/30)*U) ((U-u)/30)]
      _ ≤ 2*η := by
        rw [abs_div,abs_div,abs_of_pos (by norm_num : (0:K)<30),abs_of_pos (by norm_num : (0:K)<24)]
        dsimp [η] at *; linarith
  have h4 : |(J-w/24)*U| ≤ 80*δ*W* |u| := by
    rw [hid,show (k-w)*D*u*U = ((k-w)*U)*(D*u) by ring,abs_mul]
    by_cases hs : |u| ≤ 1
    · rw [abs_mul D u]
      calc
        |(k-w)*U| *(|D| * |u|) ≤ (40*η)*(W* |u|) :=
          mul_le_mul h2 (mul_le_mul_of_nonneg_right hD (abs_nonneg _)) (by positivity) (by positivity)
        _ ≤ _ := by
          have hη' : η≤2*δ := by dsimp [η]; nlinarith [mul_nonneg hδ (sub_nonneg.mpr hs)]
          nlinarith [mul_le_mul_of_nonneg_right hη' (show 0≤W* |u| by positivity)]
    · calc
        |(k-w)*U| * |D*u| ≤ (40*η)*W :=
          mul_le_mul h2 hDu (abs_nonneg _) (by positivity)
        _ ≤ _ := by
          have hη' : η≤2*δ* |u| := by dsimp [η]; nlinarith [mul_nonneg hδ (show 0≤ |u|-1 by linarith)]
          nlinarith [mul_le_mul_of_nonneg_right hη' hn]
  have hηW : η≤241*δ*W* |u| := by
    have h1 : |u| ≤ W* |u| := by nlinarith [mul_nonneg (show 0≤W-1 by linarith) (abs_nonneg u)]
    have hh : 1+ |u| ≤ 241*(W* |u|) := by linarith
    dsimp [η]
    calc
      δ*(1+ |u|) ≤ δ*(241*(W* |u|)) := mul_le_mul_of_nonneg_left hh hδ
      _ = _ := by ring
  have h : |u| /120 ≤ 562*δ*W* |u| := by
    calc
      |u| /120 = |((J-w/24)*U+u/120)-(J-w/24)*U| := by
        rw [show (J-w/24)*U+u/120-(J-w/24)*U = u/120 by ring,abs_div,abs_of_pos (by norm_num : (0:K)<120)]
      _ ≤ |(J-w/24)*U+u/120| + |(J-w/24)*U| := abs_sub _ _
      _ ≤ 562*δ*W* |u| := by linarith
  have hv : (1/120:K) ≤ 562*δ*W := by
    apply (mul_le_mul_iff_right₀ ha).mp
    simpa [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using h
  linarith

/-- Scalar support certificate: only the six indicated fifth-order
defects occur. The identities are supplied by a strictly triangular
five-stage tableau with the lower moments exact. -/
theorem from_moments {u k w D χ m S T Q J a U W δ : K}
    (hδ : 0≤δ) (hW : 1≤W)
    (hχ : |χ-1/120| ≤ δ/120) (hm : |m-1/60| ≤ δ/60)
    (hS : |S-1/20| ≤ δ/20) (hT : |T-1/40| ≤ δ/40)
    (hQ : |Q-1/15| ≤ δ/15) (hJ : |J-1/30| ≤ δ/30)
    (hpath : |χ| ≤ W* |u|) (hD : |D| ≤ W) (hDu : |D*u| ≤ W)
    (ha : a*χ=m-u/24) (hU : U=2-4*u-a)
    (hg : (1-k)*U=24*(1/12-S-2*m-a*(1/24-T-2*χ)))
    (hw : w*U=24*(Q-u/8-a*J))
    (hiden : J-w/24=(k-w)*D*u) :
    1/67440≤δ*W := by
  by_cases hlarge : 1/2<δ
  · nlinarith [mul_nonneg (show 0≤W-1 by linarith) hδ]
  have hsmall : δ≤1/2 := le_of_not_gt hlarge
  have hχpos : 1/240≤χ := by
    have h := (abs_le.mp hχ).1
    linarith
  have hpath' : (1/240:K)≤W* |u| := by
    calc
      _ ≤ χ := hχpos
      _ ≤ |χ| := le_abs_self _
      _ ≤ _ := hpath
  let η := δ*(1+ |u|)
  have hη : 0≤η := by dsimp [η]; positivity
  have hab : |2-5*u| ≤ 2+5* |u| := by
    calc
      |2-5*u| ≤ |(2:K)| + |5*u| := abs_sub _ _
      _ = _ := by rw [abs_mul,abs_of_nonneg (by norm_num : (0:K)≤2),abs_of_nonneg (by norm_num : (0:K)≤5)]
  have hΔ : |a-(2-5*u)| ≤ 10*η := by
    have hh : |a-(2-5*u)| *χ ≤ (10*η)/240 := by
      calc
        |a-(2-5*u)| *χ = |(a-(2-5*u))*χ| := by rw [abs_mul,abs_of_nonneg (by linarith : 0≤χ)]
        _ = |(m-1/60)-(2-5*u)*(χ-1/120)| := by
          congr 1
          linear_combination ha
        _ ≤ |m-1/60| + |(2-5*u)*(χ-1/120)| := abs_sub _ _
        _ ≤ δ/60+(2+5* |u|)*(δ/120) := by
          rw [abs_mul]
          gcongr
        _ ≤ _ := by dsimp [η]; nlinarith [mul_nonneg hδ (abs_nonneg u)]
    have hz := mul_le_mul_of_nonneg_left hχpos (abs_nonneg (a-(2-5*u)))
    linarith
  have ha' : |a| ≤ 10*(1+ |u|) := by
    calc
      |a| = |(a-(2-5*u))+(2-5*u)| := by ring_nf
      _ ≤ |a-(2-5*u)| + |2-5*u| := abs_add_le _ _
      _ ≤ 10*η+(2+5* |u|) := by linarith
      _ ≤ _ := by dsimp [η]; nlinarith [mul_nonneg (show 0≤1/2-δ by linarith) (show 0≤1+ |u| by positivity)]
  have hU' : |U-u| ≤ 10*η := by
    rw [hU,show 2-4*u-a-u=-(a-(2-5*u)) by ring,abs_neg]
    exact hΔ
  have g2 : |1/12-S-2*m| ≤ δ/12 := by
    calc
      |1/12-S-2*m| = |-(S-1/20)-2*(m-1/60)| := by ring_nf
      _ ≤ |-(S-1/20)| + |2*(m-1/60)| := abs_sub _ _
      _ ≤ _ := by rw [abs_neg,abs_mul,abs_of_nonneg (by norm_num : (0:K)≤2)]; linarith
  have gv : |1/24-T-2*χ| ≤ δ/24 := by
    calc
      |1/24-T-2*χ| = |-(T-1/40)-2*(χ-1/120)| := by ring_nf
      _ ≤ |-(T-1/40)| + |2*(χ-1/120)| := abs_sub _ _
      _ ≤ _ := by rw [abs_neg,abs_mul,abs_of_nonneg (by norm_num : (0:K)≤2)]; linarith
  have hk' : |(1-k)*U| ≤ 12*η := by
    rw [hg,abs_mul,abs_of_nonneg (by norm_num : (0:K)≤24)]
    calc
      24* |1/12-S-2*m-a*(1/24-T-2*χ)| ≤
          24*(|1/12-S-2*m| + |a*(1/24-T-2*χ)|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num)
      _ ≤ 24*(δ/12+10*(1+ |u|)*(δ/24)) := by
        rw [abs_mul]
        gcongr
      _ ≤ _ := by dsimp [η]; nlinarith [mul_nonneg hδ (abs_nonneg u)]
  have hw' : |w*U-u| ≤ 18*η := by
    rw [hw,show 24*(Q-u/8-a*J)-u=24*((Q-1/15)-a*(J-1/30)-(a-(2-5*u))/30) by ring,
      abs_mul,abs_of_nonneg (by norm_num : (0:K)≤24)]
    calc
      24* |(Q-1/15)-a*(J-1/30)-(a-(2-5*u))/30| ≤
          24*(|(Q-1/15)-a*(J-1/30)| + |(a-(2-5*u))/30|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num)
      _ ≤ 24*(|Q-1/15| + |a*(J-1/30)| + |(a-(2-5*u))/30|) := by
        linarith [abs_sub (Q-1/15) (a*(J-1/30))]
      _ ≤ 24*(δ/15+10*(1+ |u|)*(δ/30)+(10*η)/30) := by
        rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:K)<30)]
        gcongr
      _ ≤ _ := by dsimp [η]; nlinarith [mul_nonneg hδ (abs_nonneg u)]
  exact path_bound hδ hW hpath' hD hDu (by simpa only [η,mul_assoc] using hU') (by simpa only [η,mul_assoc] using hk') (by simpa only [η,mul_assoc] using hw') hJ hsmall hiden

open scoped Matrix BigOperators
/-- Each displayed cap is an absolute product along a dependency path.
Thus the maximum over paths, and in particular the sum of absolute
output path products, is an admissible W. -/
theorem tableau_path_bound (A : Matrix (Fin 5) (Fin 5) K) (b : Fin 5→K)
    (hl : ∀ i j, i≤j → A i j=0) (δ W : K)
    (hδ : 0≤δ) (hW : 1≤W)
    (hpath : |b 4 * A 4 3 * A 3 2 * A 2 1| ≤ W)
    (hD : |b 3 * A 3 2 * A 2 1| ≤ W)
    (hDu : |b 3 * A 3 2 * A 2 1 * A 1 0| ≤ W) :
    let c := A *ᵥ (1 : Fin 5→K)
    let d := A *ᵥ c
    b ⬝ᵥ d = 1/6 →
    b ⬝ᵥ (A *ᵥ d) = 1/24 →
    b ⬝ᵥ (A *ᵥ (c*c)) = 1/12 →
    b ⬝ᵥ (c*d) = 1/8 →
    |b ⬝ᵥ (A *ᵥ (A *ᵥ d))-1/120| ≤ δ/120 →
    |b ⬝ᵥ (A *ᵥ (A *ᵥ (c*c)))-1/60| ≤ δ/60 →
    |b ⬝ᵥ (A *ᵥ (c*c*c))-1/20| ≤ δ/20 →
    |b ⬝ᵥ (A *ᵥ (c*d))-1/40| ≤ δ/40 →
    |b ⬝ᵥ (c*(A *ᵥ (c*c)))-1/15| ≤ δ/15 →
    |b ⬝ᵥ (c*(A *ᵥ d))-1/30| ≤ δ/30 →
    1/67440 ≤ δ*W := by
  intro c d hd hμ hcc hcd hχ hm hS hT hQ hJ
  by_cases hlarge : 1/2<δ
  · nlinarith [mul_nonneg (show 0≤W-1 by linarith) hδ]
  have hsmall : δ≤1/2 := le_of_not_gt hlarge
  have r0 (v : Fin 5→K) : (A *ᵥ v) 0=0 := by
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,hl]
  have r1 (v : Fin 5→K) : (A *ᵥ v) 1=A 1 0*v 0 := by
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,hl]
  have r2 (v : Fin 5→K) : (A *ᵥ v) 2=A 2 0*v 0+A 2 1*v 1 := by
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,hl]
  have r3 (v : Fin 5→K) : (A *ᵥ v) 3=A 3 0*v 0+A 3 1*v 1+A 3 2*v 2 := by
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,hl]; ring
  have r4 (v : Fin 5→K) : (A *ᵥ v) 4=A 4 0*v 0+A 4 1*v 1+A 4 2*v 2+A 4 3*v 3 := by
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,hl]; ring
  have c0 : c 0=0 := r0 _
  have c1 : c 1=A 1 0 := by change (A *ᵥ (1 : Fin 5→K)) 1=_; rw [r1]; simp
  have d0 : d 0=0 := r0 _
  have d1 : d 1=0 := by change (A *ᵥ c) 1=0; rw [r1,c0,mul_zero]
  have d2 : d 2=A 2 1*c 1 := by change (A *ᵥ c) 2=_; rw [r2,c0,mul_zero,zero_add]
  have d3 : d 3=A 3 1*c 1+A 3 2*c 2 := by change (A *ᵥ c) 3=_; rw [r3,c0,mul_zero,zero_add]
  let χ := b ⬝ᵥ (A *ᵥ (A *ᵥ d))
  let m := b ⬝ᵥ (A *ᵥ (A *ᵥ (c*c)))
  let S := b ⬝ᵥ (A *ᵥ (c*c*c))
  let T := b ⬝ᵥ (A *ᵥ (c*d))
  let Q := b ⬝ᵥ (c*(A *ᵥ (c*c)))
  let J := b ⬝ᵥ (c*(A *ᵥ d))
  let u := c 1
  let k := c 3
  let w := c 4
  let D := b 3*A 3 2*A 2 1
  change |χ-1/120| ≤ δ/120 at hχ
  have hχpos : 1/240≤χ := by linarith [(abs_le.mp hχ).1]
  have hχne : χ≠0 := by linarith
  let a := (m-u/24)/χ
  let U := 2-4*u-a
  have ha : a*χ=m-u/24 := div_mul_cancel₀ _ hχne
  let P : Fin 5→K := fun i=>c i*c i-u*c i-a*d i
  have p0 : P 0=0 := by simp [P,c0,d0]
  have p1 : P 1=0 := by simp [P,u,d1]
  have hchain : χ=b 4*A 4 3*A 3 2*A 2 1*u := by
    simp [χ,u,dotProduct,Fin.sum_univ_succ,-Matrix.mulVec_mulVec,r0,r1,r2,r3,r4,d0,d1,d2]; ring
  have hnonzero : b 4*A 4 3*A 3 2≠0 := by
    intro hz
    apply hχne
    rw [hchain,hz,zero_mul,zero_mul]
  have hp2 : b 4*A 4 3*A 3 2*P 2=m-u*(b ⬝ᵥ (A *ᵥ d))-a*χ := by
    simp [P,m,χ,dotProduct,Fin.sum_univ_succ,Pi.mul_apply,-Matrix.mulVec_mulVec,r0,r1,r2,r3,r4,c0,d0,d1,d2,d3,u]; ring
  have p2 : P 2=0 := by
    rw [hμ] at hp2
    have hh : b 4*A 4 3*A 3 2*P 2=0 := by
      linear_combination hp2-ha
    exact (mul_eq_zero.mp hh).resolve_left hnonzero
  have hAP : b ⬝ᵥ (A *ᵥ P)=U/24 := by
    have hl' : b ⬝ᵥ (A *ᵥ P)=b ⬝ᵥ (A *ᵥ (c*c))-u*(b ⬝ᵥ d)-a*(b ⬝ᵥ (A *ᵥ d)) := by
      have hd' : d=A *ᵥ c := rfl
      simp [P,dotProduct,Fin.sum_univ_succ,Pi.mul_apply,-Matrix.mulVec_mulVec,r0,r1,r2,r3,r4,hd',c0]; ring
    rw [hl',hcc,hd,hμ]; dsimp [U]; ring
  have gcap : (1-k)*U=24*(1/12-S-2*m-a*(1/24-T-2*χ)) := by
    have h1 : b ⬝ᵥ (A *ᵥ (A *ᵥ P))=0 := by
      simp [dotProduct,Fin.sum_univ_succ,-Matrix.mulVec_mulVec,r0,r1,r2,r3,r4,p0,p1,p2]
    have h2 : b ⬝ᵥ (A *ᵥ (c*P))=k*(b ⬝ᵥ (A *ᵥ P)) := by
      simp [dotProduct,Fin.sum_univ_succ,Pi.mul_apply,-Matrix.mulVec_mulVec,r0,r1,r2,r3,r4,p0,p1,p2,k]; ring
    have h3 : b ⬝ᵥ (A *ᵥ (c*P))=S-u*(b ⬝ᵥ (A *ᵥ (c*c)))-a*T := by
      simp [P,S,T,dotProduct,Fin.sum_univ_succ,Pi.mul_apply,-Matrix.mulVec_mulVec,r0,r1,r2,r3,r4]; ring
    have h4 : b ⬝ᵥ (A *ᵥ (A *ᵥ P))=m-u*(b ⬝ᵥ (A *ᵥ d))-a*χ := by
      have hd' : d=A *ᵥ c := rfl
      simp [P,m,χ,dotProduct,Fin.sum_univ_succ,Pi.mul_apply,-Matrix.mulVec_mulVec,r0,r1,r2,r3,r4,hd',c0]; ring
    rw [hAP,h3,hcc] at h2
    rw [h4,hμ] at h1
    dsimp [U] at h2 ⊢
    linear_combination 24*h2+48*h1
  have wcap : w*U=24*(Q-u/8-a*J) := by
    have h1 : b ⬝ᵥ (c*(A *ᵥ P))=w*(b ⬝ᵥ (A *ᵥ P)) := by
      simp [dotProduct,Fin.sum_univ_succ,Pi.mul_apply,-Matrix.mulVec_mulVec,r0,r1,r2,r3,r4,p0,p1,p2,w]; ring
    have h2 : b ⬝ᵥ (c*(A *ᵥ P))=Q-u*(b ⬝ᵥ (c*d))-a*J := by
      have hd' : d=A *ᵥ c := rfl
      simp [P,Q,J,dotProduct,Fin.sum_univ_succ,Pi.mul_apply,-Matrix.mulVec_mulVec,r0,r1,r2,r3,r4,hd',c0]; ring
    rw [hAP,h2,hcd] at h1
    linear_combination -24*h1
  have hJid : J-w/24=(k-w)*D*u := by
    have h : J-w*(b ⬝ᵥ (A *ᵥ d))=(k-w)*D*u := by
      simp [J,w,k,D,u,dotProduct,Fin.sum_univ_succ,Pi.mul_apply,-Matrix.mulVec_mulVec,r0,r1,r2,r3,r4,d0,d1,d2]; ring
    rw [hμ] at h
    simpa only [div_eq_mul_inv,one_mul] using h
  have hp : |χ| ≤ W* |u| := by
    rw [hchain,abs_mul]
    exact mul_le_mul_of_nonneg_right hpath (abs_nonneg _)
  exact from_moments hδ hW hχ hm hS hT hQ hJ hp hD (by simpa only [D,u,c1] using hDu)
    ha rfl gcap wcap hJid

#print axioms tableau_path_bound
#print axioms from_moments
#print axioms path_bound
end RKResearch.Certified.QuantitativeFive
