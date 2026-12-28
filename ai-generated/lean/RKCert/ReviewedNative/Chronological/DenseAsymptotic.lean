module
public import RKCert.ReviewedNative.Chronological.DenseReflectedAppend
public import Mathlib.Analysis.Real.Sqrt
public import RKCert.ReviewedNative.Chronological.SharpLimit
@[expose] public section
namespace RKResearch.Certified.Graded.DenseLift
open Real
noncomputable section

theorem sqrt_nat_floor (n : ℕ) :
    (Nat.sqrt n : ℝ)≤Real.sqrt n ∧ Real.sqrt n<(Nat.sqrt n : ℝ)+1 := by
  constructor
  · apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    exact_mod_cast Nat.sqrt_le' n
  · apply (Real.sqrt_lt (by positivity) (by positivity)).mpr
    exact_mod_cast Nat.lt_succ_sqrt' n

/-- The jump scale can be compared to sqrt n with an arbitrary
large fixed multiplier, while its relative size tends to zero. -/
theorem denseJump_large (h n : ℕ) (hh : 2≤h) (hn : 16*h^4≤n) :
    (h:ℝ)*Real.sqrt n≤(denseJump n:ℝ) ∧
      (h:ℝ)*(denseJump n:ℝ)≤(n:ℝ) := by
  let N : ℝ := n
  let H : ℝ := h
  let a : ℝ := Nat.sqrt n
  let b : ℝ := Nat.sqrt (n*Nat.sqrt n)
  let S := Real.sqrt N
  have H2 : 2≤H := by change (2:ℝ)≤(h:ℝ); exact_mod_cast hh
  have N4 : 16*H^4≤N := by change 16*(h:ℝ)^4≤(n:ℝ); exact_mod_cast hn
  have hH : 0≤H := by positivity
  have hN : 0≤N := by positivity
  have hS : 0≤S := Real.sqrt_nonneg _
  have S2 : S^2=N := Real.sq_sqrt hN
  have hSa : a≤S := (sqrt_nat_floor n).1
  have hSa' : S<a+1 := (sqrt_nat_floor n).2
  have ha0 : 0≤a := by positivity
  have hb0 : 0≤b := by positivity
  have hS4 : 4*H^2≤S := by
    apply (Real.le_sqrt (by positivity) hN).mpr
    nlinarith only [N4]
  have ha : 2*H^2≤a := by nlinarith only [hS4,hSa',H2,sq_nonneg (H-2)]
  have hNa : 0≤N*a := mul_nonneg hN ha0
  have hB := sqrt_nat_floor (n*Nat.sqrt n)
  push_cast at hB
  change b≤Real.sqrt (N*a) ∧ Real.sqrt (N*a)<b+1 at hB
  have b2 : b^2≤N*a := (Real.le_sqrt hb0 hNa).mp hB.1
  have b2' : N*a<(b+1)^2 := (Real.sqrt_lt hNa (by positivity)).mp hB.2
  have hs4' : 2≤S := by nlinarith only [hS4,H2,sq_nonneg (H-2)]
  have hHS : 4≤H*S := by nlinarith only [mul_le_mul H2 hs4' (by norm_num : (0:ℝ)≤2) hH]
  have hb : H*S≤b := by
    have hc : (H*S+1)^2≤N*a := calc
      _ ≤ 2*(H*S)^2 := by nlinarith only [hHS,sq_nonneg (H*S-2)]
      _ = N*(2*H^2) := by rw [← S2]; ring
      _ ≤ N*a := mul_le_mul_of_nonneg_left ha hN
    have hb' : H*S+1<b+1 := by
      by_contra! hf
      have hh' := pow_le_pow_left₀ (show 0≤b+1 by positivity) hf 2
      linarith
    linarith
  have hHa : H^2*a≤N := calc
    _ ≤ S*a := mul_le_mul_of_nonneg_right (by linarith only [hS4,sq_nonneg H]) ha0
    _ ≤ S*S := mul_le_mul_of_nonneg_left hSa hS
    _ = N := by nlinarith only [S2]
  have hHb : H*b≤N := by
    have h1 : (H*b)^2≤N^2 := calc
      _ = H^2*b^2 := by ring
      _ ≤ H^2*(N*a) := mul_le_mul_of_nonneg_left b2 (sq_nonneg H)
      _ = N*(H^2*a) := by ring
      _ ≤ N*N := mul_le_mul_of_nonneg_left hHa hN
      _ = N^2 := by ring
    exact (sq_le_sq₀ (mul_nonneg hH hb0) hN).mp h1
  have hcap : H*S≤((n/2+1 : ℕ):ℝ) := by
    have hhalf : N≤2*((n/2+1 : ℕ):ℝ) := by change (n:ℝ)≤2*((n/2+1 : ℕ):ℝ); exact_mod_cast (show n≤2*(n/2+1) by omega)
    have hS2 : 2*H≤S := by nlinarith only [hS4,H2,sq_nonneg (H-1)]
    have hSS := mul_le_mul_of_nonneg_right hS2 hS
    nlinarith only [hhalf,hSS,S2]
  constructor
  · unfold denseJump
    push_cast
    exact le_min (by simpa using hcap) (hb.trans (le_max_right _ _))
  · unfold denseJump
    push_cast
    have hB1 : 1≤b := by linarith only [hHS,hb]
    change H * min ((n / 2 : ℕ) + (1:ℝ)) (max 1 b) ≤ N
    rw [max_eq_right hB1]
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hH).trans hHb

/-- The even circuit dimension exceeds sqrt(n+w) by at most three. -/
theorem denseDimension_le (n w : ℕ) :
    (denseDimension n w : ℝ)≤Real.sqrt ((n+w : ℕ):ℝ)+3 := by
  have h : denseDimension n w≤Nat.sqrt (n+w)+3 := by
    unfold denseDimension
    omega
  have hc : (denseDimension n w : ℝ)≤(Nat.sqrt (n+w):ℝ)+3 := by exact_mod_cast h
  linarith only [hc,(sqrt_nat_floor (n+w)).1]

/-- Algebraic potential whose drops pay for the dense lift costs. -/
def densePotential (n : ℕ) : ℝ := (n:ℝ)*Real.sqrt n

theorem densePotential_nonneg (n : ℕ) : 0≤densePotential n := by
  unfold densePotential
  positivity

theorem densePotential_mono : Monotone densePotential := by
  intro n m h
  unfold densePotential
  exact mul_le_mul (by exact_mod_cast h) (Real.sqrt_le_sqrt (by exact_mod_cast h))
    (Real.sqrt_nonneg _) (by positivity)

set_option maxHeartbeats 400000 in
theorem liftCost_potential_scaled (h n d : ℕ) (c : ℝ) (hc1 : 1≤c)
    (hbound : (d:ℝ)≤c*Real.sqrt ((n+(denseJump n-1):ℕ):ℝ)+3)
    (hh : 2≤h) (hn : 16*h^4≤n) :
    3*((h:ℝ)-1)*((if denseJump n≤1 then n else n+(denseJump n-1+2*d-1)*d:ℕ):ℝ)≤
      2*(c*(h:ℝ)+2*c+1+8*c^2)*(densePotential n-densePotential (n-denseJump n)) := by
  let H : ℝ := h
  let N : ℝ := n
  let S := Real.sqrt N
  let r := denseJump n
  let R : ℝ := r
  let D : ℝ := d
  let k := n-r
  let J : ℝ := k
  let T := Real.sqrt J
  let cost : ℝ := ((if r≤1 then n else n+(r-1+2*d-1)*d:ℕ):ℝ)
  have hc0 : 0≤c := by linarith
  have H2 : 2≤H := by change (2:ℝ)≤(h:ℝ); exact_mod_cast hh
  have N4 : 16*H^4≤N := by change 16*(h:ℝ)^4≤(n:ℝ); exact_mod_cast hn
  have hH : 0≤H := by positivity
  have Hpos : 0<H := by linarith only [H2]
  have hN : 0≤N := by positivity
  have hS : 0≤S := Real.sqrt_nonneg _
  have S2 : S^2=N := Real.sq_sqrt hN
  have hR : 0≤R := by positivity
  have hD : 0≤D := by positivity
  have hJ : 0≤J := by positivity
  have hT : 0≤T := Real.sqrt_nonneg _
  have T2 : T^2=J := Real.sq_sqrt hJ
  have hp : 0<n := by
    have Hn : 0<16*h^4 := by positivity
    omega
  have hrn : r≤n := (denseJump_bounds n hp).2.1
  have hJR : J+R=N := by
    change ((n-r:ℕ):ℝ)+(r:ℝ)=(n:ℝ)
    exact_mod_cast Nat.sub_add_cancel hrn
  have hJump := denseJump_large h n hh hn
  change H*S≤R ∧ H*R≤N at hJump
  have hS4 : 4*H^2≤S := by
    apply (Real.le_sqrt (by positivity) hN).mpr
    nlinarith only [N4]
  have hs3 : 3*H≤S := by nlinarith only [hS4,H2,sq_nonneg (H-1)]
  have hs2 : 2≤S := by nlinarith only [hS4,H2,sq_nonneg (H-2)]
  have hr4 : 4≤R := by
    have he := mul_le_mul H2 hs2 (by norm_num : (0:ℝ)≤2) hH
    linarith only [he,hJump.1]
  have hr : ¬r≤1 := by
    intro he
    have he' : R≤1 := by change (r:ℝ)≤1; exact_mod_cast he
    linarith only [he',hr4]
  have hd' : D≤c*Real.sqrt (N+R)+3 := calc
    _ ≤ c*Real.sqrt ((n+(r-1):ℕ):ℝ)+3 := hbound
    _ ≤ _ := by
      have he : ((r-1:ℕ):ℝ)≤R := by change ((r-1:ℕ):ℝ)≤(r:ℝ); exact_mod_cast Nat.sub_le r 1
      have he' : ((n+(r-1):ℕ):ℝ)≤N+R := by
        push_cast
        linarith only [he]
      linarith only [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he') hc0]
  have hS' : H*Real.sqrt (N+R)≤(H+1)*S := by
    have he : (H*Real.sqrt (N+R))^2≤((H+1)*S)^2 := calc
      _ = H^2*(N+R) := by rw [mul_pow,Real.sq_sqrt (add_nonneg hN hR)]
      _ ≤ (H+1)^2*N := by
        have h1 := mul_le_mul_of_nonneg_left hJump.2 hH
        have h2 := mul_nonneg hN hH
        nlinarith only [h1,h2,hN]
      _ = ((H+1)*S)^2 := by rw [mul_pow,S2]
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp he
  have hdH : H*D≤c*(H+2)*S := by
    have he := mul_le_mul_of_nonneg_left hd' hH
    have he2 := mul_le_mul_of_nonneg_left hS' hc0
    have he3 := mul_le_mul_of_nonneg_right (show 0≤c-1 by linarith) hS
    nlinarith only [he,he2,he3,hs3]
  have hd2 : D≤2*c*S := by
    have he : c*(H+2)*S≤H*(2*c*S) := by
      have hh' := mul_nonneg (show 0≤H-2 by linarith only [H2]) (mul_nonneg hc0 hS)
      nlinarith only [hh']
    exact le_of_mul_le_mul_left (hdH.trans he) Hpos
  have hc : cost≤N+R*D+2*D^2 := by
    change ((if r≤1 then n else n+(r-1+2*d-1)*d:ℕ):ℝ)≤N+R*D+2*D^2
    rw [if_neg hr]
    have e : r-1+2*d-1≤r+2*d := by omega
    have e' := Nat.mul_le_mul_right d e
    have E : n+(r-1+2*d-1)*d≤n+(r+2*d)*d := Nat.add_le_add_left e' _
    have H' : ((n+(r-1+2*d-1)*d:ℕ):ℝ)≤N+(R+2*D)*D := by
      change ((n+(r-1+2*d-1)*d:ℕ):ℝ)≤(n:ℝ)+((r:ℝ)+2*(d:ℝ))*(d:ℝ)
      exact_mod_cast E
    nlinarith only [H']
  have hc' : H*cost≤(c*H+2*c+1+8*c^2)*R*S := by
    have h1 := mul_le_mul_of_nonneg_left hc hH
    have h2 := mul_le_mul_of_nonneg_left hdH hR
    have h3 : D^2≤4*c^2*N := by
      have he := (sq_le_sq₀ hD (by positivity)).mpr hd2
      have he' := congrArg (fun z : ℝ=>4*c^2*z) S2
      nlinarith only [he,he']
    have h4 := mul_le_mul_of_nonneg_left h3 hH
    have h5 := mul_le_mul_of_nonneg_right hJump.1 hS
    have h5' : H*N≤R*S := by nlinarith only [h5,congrArg (H*·) S2]
    have h6 := mul_le_mul_of_nonneg_left h5' (show 0≤8*c^2 by positivity)
    nlinarith only [h1,h2,h4,h5',h6]
  have htH : (H-1)*S≤H*T := by
    have he : ((H-1)*S)^2≤(H*T)^2 := calc
      _ = (H-1)^2*N := by rw [mul_pow,S2]
      _ ≤ H^2*J := by
        have h1 := mul_le_mul_of_nonneg_left hJump.2 hH
        have h2 := mul_nonneg (show 0≤H-1 by linarith only [H2]) hN
        have h3 := congrArg (H^2*·) hJR
        nlinarith only [h1,h2,h3]
      _ = _ := by rw [mul_pow,T2]
    exact (sq_le_sq₀ (mul_nonneg (by linarith only [H2]) hS) (mul_nonneg hH hT)).mp he
  have hpot : 3*R*T≤2*(N*S-J*T) := by
    have he := mul_nonneg (sq_nonneg (S-T)) (show 0≤2*S+T by positivity)
    have h1 := congrArg (fun x : ℝ=>x*S) S2
    have h2 := congrArg (fun x : ℝ=>x*T) T2
    have h3 := congrArg (fun x : ℝ=>x*T) S2
    have h4 := congrArg (fun x : ℝ=>x*T) hJR
    nlinarith only [he,h1,h2,h3,h4]
  have hpay : 3*(H-1)*R*S≤2*H*(N*S-J*T) := by
    have h1 := mul_le_mul_of_nonneg_left htH (show 0≤3*R by positivity)
    have h2 := mul_le_mul_of_nonneg_left hpot hH
    nlinarith only [h1,h2]
  have h1 := mul_le_mul_of_nonneg_left hc' (show 0≤3*(H-1) by linarith only [H2])
  have h2 := mul_le_mul_of_nonneg_left hpay (show 0≤c*H+2*c+1+8*c^2 by positivity)
  have he : H*(3*(H-1)*cost)≤H*(2*(c*H+2*c+1+8*c^2)*(N*S-J*T)) := by
    nlinarith only [h1,h2]
  exact le_of_mul_le_mul_left he Hpos

set_option maxHeartbeats 400000 in
theorem denseLiftCost_potential (h n : ℕ) (hh : 2≤h) (hn : 16*h^4≤n) :
    3*((h:ℝ)-1)*(denseLiftCost n (denseJump n):ℝ)≤
      2*((h:ℝ)+11)*(densePotential n-densePotential (n-denseJump n)) := by
  have h' := liftCost_potential_scaled h n (denseDimension n (denseJump n-1)) 1 (by norm_num)
    (by simpa using denseDimension_le n (denseJump n-1)) hh hn
  rw [show (1:ℝ)*(h:ℝ)+2*1+1+8*1^2=(h:ℝ)+11 by ring] at h'
  exact h'


/-- The finitely many short initial orders are charged once, not at
every step of the recursion. This overestimate is chosen for simple
arithmetic, not as an optimized quantitative constant. -/
def denseTail (h : ℕ) : ℕ := ∑ i ∈ Finset.range (16*h^4), denseCost i

theorem denseCost_potential (h : ℕ) (hh : 2≤h) (n : ℕ) :
    3*((h:ℝ)-1)*(denseCost n:ℝ)≤
      2*((h:ℝ)+11)*densePotential n+3*((h:ℝ)-1)*(denseTail h:ℝ) := by
  have hH : (2:ℝ)≤(h:ℝ) := by exact_mod_cast hh
  have hcoef : 0≤3*((h:ℝ)-1) := by linarith only [hH]
  induction n using Nat.strong_induction_on
  rename_i n ih
  by_cases hs : n<16*h^4
  · have he : denseCost n≤denseTail h := by
      unfold denseTail
      exact Finset.single_le_sum (f:=denseCost) (fun i _=>Nat.zero_le _) (Finset.mem_range.mpr hs)
    have h1 := mul_le_mul_of_nonneg_left (show (denseCost n:ℝ)≤(denseTail h:ℝ) by exact_mod_cast he) hcoef
    have h2 := mul_nonneg (show 0≤2*((h:ℝ)+11) by positivity) (densePotential_nonneg n)
    linarith only [h1,h2]
  · have hn : 0<n := by
      have e : 0<16*h^4 := by positivity
      omega
    have hk : n-denseJump n<n := by
      have e := (denseJump_bounds n hn).1
      omega
    have h1 := ih (n-denseJump n) hk
    have h2 := denseLiftCost_potential h n hh (by omega)
    conv_lhs => rw [denseCost]
    simp only [show n≠0 by omega,dite_false,Nat.cast_add]
    linarith only [h1,h2]

/-- The two reflected dense orders are each at most half of p.
The potential comparison uses exact square roots, not asymptotic
notation or real-variable integration. -/
theorem halfPotential (p : ℕ) :
    densePotential (p/2)+densePotential (p-p/2-1)≤
      Real.sqrt 2 / 2 * densePotential p := by
  let P : ℝ := p
  have h1 : (p/2:ℕ)≤p := by omega
  have h2 : p-p/2-1≤p/2 := by omega
  have hhalf : ((p/2:ℕ):ℝ)≤P/2 := by
    have e : 2*(p/2)≤p := by omega
    have e' : 2*((p/2:ℕ):ℝ)≤P := by change 2*((p/2:ℕ):ℝ)≤(p:ℝ); exact_mod_cast e
    linarith only [e']
  have he := mul_le_mul hhalf (Real.sqrt_le_sqrt hhalf)
    (Real.sqrt_nonneg _) (show 0≤P/2 by positivity)
  have he' : densePotential (p/2)≤P/2*Real.sqrt (P/2) := he
  have hs : Real.sqrt (P/2)=Real.sqrt 2/2*Real.sqrt P := by
    have hsq : (Real.sqrt (P/2))^2=(Real.sqrt 2/2*Real.sqrt P)^2 := by
      rw [Real.sq_sqrt (by positivity),mul_pow,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2),
        Real.sq_sqrt (by positivity)]
      ring
    exact le_antisymm ((sq_le_sq₀ (by positivity) (by positivity)).mp hsq.le)
      ((sq_le_sq₀ (by positivity) (by positivity)).mp hsq.ge)
  have hm := densePotential_mono h2
  rw [hs] at he'
  change _≤Real.sqrt 2/2*(P*Real.sqrt P)
  linarith only [hm,he']


/-- Exact upper budget inequality, uniformly in both approximation
parameter h and method order p. -/
theorem sharpCost_potential (h : ℕ) (hh : 2≤h) (p : ℕ) :
    3*((h:ℝ)-1)*(sharpCost p:ℝ)≤
      ((h:ℝ)+11)*Real.sqrt 2*densePotential p+
      3*((h:ℝ)-1)*(p:ℝ)+6*((h:ℝ)-1)*(denseTail h:ℝ) := by
  have H := denseCost_potential h hh (p/2)
  have J := denseCost_potential h hh (p-p/2-1)
  have E := mul_le_mul_of_nonneg_left (halfPotential p)
    (show 0≤2*((h:ℝ)+11) by positivity)
  unfold sharpCost
  push_cast
  linarith only [H,J,E]

/-- The certified explicit stage budget has leading upper coefficient
sqrt(2)/3. This epsilon formulation is algebraic and uses no extra
limit framework. -/
theorem sharpCost_asymptotic (ε : ℝ) (hε : 0<ε) :
    ∃ N : ℕ, ∀ p≥N, 3*(sharpCost p:ℝ)≤(Real.sqrt 2+ε)*densePotential p := by
  obtain ⟨h,hh⟩ := exists_nat_gt (max 2 (1+48/ε))
  let H : ℝ := h
  have hH : 2≤H := le_of_lt ((le_max_left _ _).trans_lt hh)
  have hHn : 2≤h := by exact_mod_cast (show (2:ℝ)≤(h:ℝ) from hH)
  have hH1 : 1≤H-1 := by linarith only [hH]
  have hhp : 48≤(H-1)*ε := by
    have he : 1+48/ε≤H := le_of_lt ((le_max_right _ _).trans_lt hh)
    have he' : 48/ε≤H-1 := by linarith only [he]
    exact (div_le_iff₀ hε).mp he'
  have hD : Real.sqrt 2≤2 := by
    exact (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have hD0 : 0≤Real.sqrt 2 := Real.sqrt_nonneg _
  have hcoef : (H+11)*Real.sqrt 2≤(H-1)*(Real.sqrt 2+ε/2) := by
    nlinarith only [hhp,hD]
  let B : ℝ := denseTail h
  have hB : 0≤B := by positivity
  obtain ⟨r,hr⟩ := exists_nat_gt (max 1 (max (12/ε) (24*B/ε)))
  let N := r^2
  refine ⟨N,?_⟩
  intro p hp
  let P : ℝ := p
  let T := Real.sqrt P
  have hR : (1:ℝ)≤(r:ℝ) := le_of_lt ((le_max_left _ _).trans_lt hr)
  have hT : (r:ℝ)≤T := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    change (r:ℝ)^2≤(p:ℝ)
    exact_mod_cast hp
  have hT1 : 1≤T := hR.trans hT
  have hP1 : 1≤P := by
    have he : 1≤T^2 := by nlinarith only [hT1,sq_nonneg (T-1)]
    simpa [T,Real.sq_sqrt (show 0≤P by positivity)] using he
  have hTε : 12≤ε*T := by
    have he : 12/ε≤T := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_of_lt hr))).trans hT
    have := (div_le_iff₀ hε).mp he
    linarith only [this]
  have hTεB : 24*B≤ε*T := by
    have he : 24*B/ε≤T := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_of_lt hr))).trans hT
    have := (div_le_iff₀ hε).mp he
    linarith only [this]
  have hP : 0≤P := by positivity
  have hT0 : 0≤T := by linarith only [hT1]
  have hC0 := sharpCost_potential h hHn p
  change 3*(H-1)*(sharpCost p:ℝ)≤(H+11)*Real.sqrt 2*(P*T)+3*(H-1)*P+6*(H-1)*B at hC0
  have g1 := mul_le_mul_of_nonneg_right hcoef (mul_nonneg hP hT0)
  have g2 := mul_le_mul_of_nonneg_right hTε (mul_nonneg (show 0≤H-1 by linarith only [hH]) hP)
  have g3 := mul_le_mul_of_nonneg_right hTεB (show 0≤H-1 by linarith only [hH])
  have g4 := mul_le_mul_of_nonneg_right hP1 (mul_nonneg (show 0≤H-1 by linarith only [hH]) (mul_nonneg hε.le hT0))
  have G : (H-1)*(3*(sharpCost p:ℝ))≤(H-1)*((Real.sqrt 2+ε)*(P*T)) := by
    nlinarith only [hC0,g1,g2,g3,g4]
  exact le_of_mul_le_mul_left G (by linarith only [hH])

/-- Sharp upper coefficient with the same squared rational comparison
as the universal lower theorem. -/
theorem rk_sharp_upper_of_provider {F : Type*} [Field F] [CharZero F]
    (provider : FinCircuitProvider F) (ε : ℝ) (hε : 0<ε) :
    ∃ N : ℕ, ∀ p≥N, ∃ s : ℕ,
      (9:ℝ)*(s:ℝ)^2≤(2+ε)*(p:ℝ)^3 ∧
      ∃ A : Matrix (Fin s) (Fin s) F, ∃ b, RKResearch.ERK A ∧ RKResearch.HasOrder p A b := by
  let δ := min 1 (ε/5)
  have hδ : 0<δ := by dsimp [δ]; exact lt_min (by norm_num) (by positivity)
  have hδ1 : δ≤1 := min_le_left _ _
  have hδε : 5*δ≤ε := by
    have h := min_le_right (1:ℝ) (ε/5)
    change δ≤ε/5 at h
    linarith only [h]
  obtain ⟨N,hN⟩ := sharpCost_asymptotic δ hδ
  refine ⟨N,fun p hp=>⟨sharpCost p,?_,exists_erk_sharpCost_of_provider provider p⟩⟩
  have h := hN p hp
  have hP : 0≤(p:ℝ) := by positivity
  have hD : Real.sqrt 2≤2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have hD0 : 0≤Real.sqrt 2 := Real.sqrt_nonneg _
  have hs : (Real.sqrt 2+δ)^2≤2+ε := by
    have h1 := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
    have h2 := mul_le_mul_of_nonneg_right hD hδ.le
    have h3 := mul_le_mul_of_nonneg_right hδ1 hδ.le
    nlinarith only [h1,h2,h3,hδε]
  have h1 := (sq_le_sq₀ (show 0≤3*(sharpCost p:ℝ) by positivity)
    (mul_nonneg (add_nonneg hD0 hδ.le) (densePotential_nonneg p))).mpr h
  calc
    _ = (3*(sharpCost p:ℝ))^2 := by ring
    _ ≤ ((Real.sqrt 2+δ)*densePotential p)^2 := h1
    _ = (Real.sqrt 2+δ)^2*(p:ℝ)^3 := by
      unfold densePotential
      rw [mul_pow,mul_pow,Real.sq_sqrt hP]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (by positivity)


theorem rk_sharp_upper_ivt {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (ivt : RKResearch.Certified.Graded.SquareCircuit.PolynomialIVT F) (ε : ℝ) (hε : 0<ε) :
    ∃ N : ℕ, ∀ p≥N, ∃ s : ℕ,
      (9:ℝ)*(s:ℝ)^2≤(2+ε)*(p:ℝ)^3 ∧
      ∃ A : Matrix (Fin s) (Fin s) F, ∃ b, RKResearch.ERK A ∧ RKResearch.HasOrder p A b :=
  rk_sharp_upper_of_provider (exists_fin_circuit_ivt ivt) ε hε

theorem rk_sharp_upper_real (ε : ℝ) (hε : 0<ε) :
    ∃ N : ℕ, ∀ p≥N, ∃ s : ℕ,
      (9:ℝ)*(s:ℝ)^2≤(2+ε)*(p:ℝ)^3 ∧
      ∃ A : Matrix (Fin s) (Fin s) ℝ, ∃ b, RKResearch.ERK A ∧ RKResearch.HasOrder p A b :=
  rk_sharp_upper_ivt RKResearch.Certified.Graded.SquareCircuit.real_polynomialIVT ε hε

/-- Matching upper and lower squared asymptotic coefficients in one
theorem. The lower bound holds for every admissible nonzero
commutative ring and all lower-triangular tableaux. The upper
bound is realized by an actual real explicit tableau. -/
theorem rk_sharp_bracket_of_provider {F : Type*} [Field F] [CharZero F]
    (provider : FinCircuitProvider F) (ε : ℚ) (hε : 0<ε) :
    ∃ N : ℕ, ∀ p≥N,
      (∀ (n : ℕ) (R : Type*) [CommRing R] [Nontrivial R]
        (A : Matrix (Fin n) (Fin n) R) (b : Fin n→R),
        RKResearch.HasOrder p A b → A.IsLowerTriangular →
        (2-ε)*(p:ℚ)^3≤9*(n:ℚ)^2) ∧
      (∃ s : ℕ, 9*(s:ℚ)^2≤(2+ε)*(p:ℚ)^3 ∧
        ∃ A : Matrix (Fin s) (Fin s) F, ∃ b, RKResearch.ERK A ∧ RKResearch.HasOrder p A b) := by
  obtain ⟨N₁,h₁⟩ := RKResearch.Certified.Graded.Chronological.rk_sharp_asymptotic_ring ε hε
  have hε' : 0<(ε:ℝ) := by exact_mod_cast hε
  obtain ⟨N₂,h₂⟩ := rk_sharp_upper_of_provider provider (ε:ℝ) hε'
  refine ⟨max N₁ N₂,fun p hp=>⟨?_,?_⟩⟩
  · intro n R _ _ A b hord hA
    exact h₁ p n R A b ((le_max_left _ _).trans hp) hord hA
  · obtain ⟨s,hs,A,b,hA,hb⟩ := h₂ p ((le_max_right _ _).trans hp)
    exact ⟨s,by exact_mod_cast hs,A,b,hA,hb⟩



theorem rk_sharp_bracket_ivt {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (ivt : RKResearch.Certified.Graded.SquareCircuit.PolynomialIVT F) (ε : ℚ) (hε : 0<ε) :
    ∃ N : ℕ, ∀ p≥N,
      (∀ (n : ℕ) (R : Type*) [CommRing R] [Nontrivial R]
        (A : Matrix (Fin n) (Fin n) R) (b : Fin n→R),
        RKResearch.HasOrder p A b → A.IsLowerTriangular →
        (2-ε)*(p:ℚ)^3≤9*(n:ℚ)^2) ∧
      (∃ s : ℕ, 9*(s:ℚ)^2≤(2+ε)*(p:ℚ)^3 ∧
        ∃ A : Matrix (Fin s) (Fin s) F, ∃ b, RKResearch.ERK A ∧ RKResearch.HasOrder p A b) :=
  rk_sharp_bracket_of_provider (exists_fin_circuit_ivt ivt) ε hε

theorem rk_sharp_bracket (ε : ℚ) (hε : 0<ε) :
    ∃ N : ℕ, ∀ p≥N,
      (∀ (n : ℕ) (R : Type*) [CommRing R] [Nontrivial R]
        (A : Matrix (Fin n) (Fin n) R) (b : Fin n→R),
        RKResearch.HasOrder p A b → A.IsLowerTriangular →
        (2-ε)*(p:ℚ)^3≤9*(n:ℚ)^2) ∧
      (∃ s : ℕ, 9*(s:ℚ)^2≤(2+ε)*(p:ℚ)^3 ∧
        ∃ A : Matrix (Fin s) (Fin s) ℝ, ∃ b, RKResearch.ERK A ∧ RKResearch.HasOrder p A b) :=
  rk_sharp_bracket_ivt RKResearch.Certified.Graded.SquareCircuit.real_polynomialIVT ε hε

end
end RKResearch.Certified.Graded.DenseLift
