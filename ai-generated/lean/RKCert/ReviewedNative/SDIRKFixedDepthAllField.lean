module

public import RKCert.ReviewedNative.SDIRKFixedDepthOddSeed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Exact ordinary SDIRK over any factorial-paid field -/

namespace RKResearch.Certified.SDIRKReusableCohorts

open FiniteRootedTree ParametricNodalMoments
open scoped Matrix

/-- An actual two-row seed at every field paying order two,
including fields in which the next integer vanishes. -/
theorem exists_paidDiagonalOneTwoSeed {K : Type*} [Field K] (paid : ((2 : ℕ).factorial : K)≠0) :
    ∃ (A : Matrix (Fin 2) (Fin 2) K) (b : Fin 2 → K),
      A.IsLowerTriangular ∧ (∀ i, A i i=1) ∧ HasOrder 2 A b ∧ ¬HasOrder 3 A b := by
  let A : Matrix (Fin 2) (Fin 2) K := fun i j => if i=j then 1 else if j < i then -1 else 0
  let b : Fin 2 → K := fun _ => (2 : K)⁻¹
  have two : (2 : K)≠0 := natCast_ne_zero_of_paid_factorial paid (by decide) le_rfl
  have inv : (2 : K)*(2 : K)⁻¹=1 := mul_inv_cancel₀ two
  have lower : A.IsLowerTriangular := by
    change ∀ ⦃i j : Fin 2⦄, i<j → A i j=0
    intro i j ij
    simp [A,ne_of_lt ij,not_lt_of_ge ij.le]
  have clocks : A *ᵥ 1 = ![(1 : K),0] := by
    ext i
    fin_cases i <;> simp [A,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  have unitRead : b ⬝ᵥ (1 : Fin 2 → K)=1 := by
    simpa [b,dotProduct,Fin.sum_univ_two] using inv
  have moment : b ⬝ᵥ (A *ᵥ 1)=(2 : K)⁻¹ := by
    rw [clocks]
    simp [b,dotProduct,Fin.sum_univ_two]
  have nextMoment : b ⬝ᵥ (A *ᵥ 1)^2=(2 : K)⁻¹ := by
    rw [clocks]
    simp [b,dotProduct,Fin.sum_univ_two]
  have onlyLeaf (t : FiniteRootedTree) (small : (t.order : ℕ)≤1) : t=leaf := by
    cases t with
    | leaf => rfl
    | butcherProduct u v =>
      have pu := u.order.pos
      have pv := v.order.pos
      have sum : ((u ◂ v).order : ℕ)=(u.order : ℕ)+(v.order : ℕ) := rfl
      omega
  refine ⟨A,b,lower,fun i => by simp [A],?_,?_⟩
  · intro t ht
    cases t with
    | leaf =>
      simpa [factorial] using unitRead
    | butcherProduct u v =>
      have pu := u.order.pos
      have pv := v.order.pos
      have sum : ((u ◂ v).order : ℕ)=(u.order : ℕ)+(v.order : ℕ) := rfl
      rw [onlyLeaf u (by omega),onlyLeaf v (by omega)]
      have fac : (leaf ◂ leaf).factorial=2 := rfl
      rw [fac]
      simp only [Φ,one_mul]
      rw [moment]
      exact inv
  · intro next
    have bad := next.hasQuadratureOrder 2 (by decide)
    change (3 : K)*(b ⬝ᵥ (A *ᵥ 1)^2)=1 at bad
    rw [nextMoment] at bad
    have impossible : (2 : K)⁻¹=0 := by
      calc
        _ = (3 : K)*(2 : K)⁻¹-(2 : K)*(2 : K)⁻¹ := by ring
        _ = 0 := by rw [bad,inv,sub_self]
    exact inv_ne_zero two impossible

/-- A small-target fallback with no box assumption. The two literal
seeds cover both parities, using exactly the existing paid selective
two-order lift at each continuation. -/
private theorem exists_paidExactFallback {K : Type*} [Field K] (p : ℕ)
    (positive : 0<p) (paid : (p.factorial : K)≠0) :
    ∃ (s : ℕ) (A : Matrix (Fin s) (Fin s) K) (b : Fin s → K),
      s≤p*p ∧ A.IsLowerTriangular ∧ (∀ i, A i i=1) ∧ HasOrder p A b ∧ ¬HasOrder (p+1) A b := by
  by_cases even : p%2=0
  · let k := (p-2)/2
    have ep : 2+2*k=p := by dsimp [k]; omega
    have twoPaid : ((2 : ℕ).factorial : K)≠0 := by
      obtain ⟨a,eq⟩ := Nat.factorial_dvd_factorial (show 2≤p by omega)
      intro zero
      exact paid (by rw [eq,Nat.cast_mul,zero,zero_mul])
    obtain ⟨A,b,lo,di,ord,exactOrder⟩ := exists_paidDiagonalOneTwoSeed twoPaid
    have tailPaid : (((2+2*k).factorial) : K)≠0 := by rwa [ep]
    obtain ⟨A',b',lo',di',ord',exactOrder'⟩ :=
      exists_paidSelectiveReflectedExtension (by decide : 0<2) ord exactOrder lo di k tailPaid
    have width : 2+k*(2+k+2)≤p*p := by
      rw [← ep]
      nlinarith only [Nat.zero_le k,Nat.zero_le (k*k)]
    rw [ep] at ord' exactOrder'
    exact ⟨_,A',b',width,lo',di',ord',exactOrder'⟩
  · let k := (p-1)/2
    have op : 1+2*k=p := by dsimp [k]; omega
    obtain ⟨A,b,lo,di,ord,exactOrder⟩ := exists_diagonalOneSeed (K:=K)
    have tailPaid : (((1+2*k).factorial) : K)≠0 := by rwa [op]
    obtain ⟨A',b',lo',di',ord',exactOrder'⟩ :=
      exists_paidSelectiveReflectedExtension (by decide : 0<1) ord exactOrder lo di k tailPaid
    have width : 1+k*(1+k+2)≤p*p := by
      rw [← op]
      nlinarith only [Nat.zero_le k,Nat.zero_le (k*k)]
    rw [op] at ord' exactOrder'
    exact ⟨_,A',b',width,lo',di',ord',exactOrder'⟩


/-- The integer multiplier in the explicit leading-width statement.
At large targets this is floor(p^(1/4))−1. -/
def fixedDepthLeadingScale (p : ℕ) : ℕ := max 1 (Nat.sqrt (Nat.sqrt p)-1)

private theorem fixedDepthOddLarge_width {L N p : ℕ} (big : 10≤L)
    (steady : fixedDepthFirstLoan L<N) (pBig : 2≤p)
    (ends : 2*N+1+6*(L*L)≤p) (fourth : (L*L)*(L*L)≤p) :
    8*(L-1)*(fixedDepthOddExtendedWidth L N+(p+1)) ≤ (L-1+512)*(p*p) := by
  let g := L-1
  let a := L*L
  have aPay : a≤p := (Nat.le_mul_self a).trans fourth
  have gL : g≤L := Nat.sub_le _ _
  have gPay : g≤p := (gL.trans (Nat.le_mul_self L)).trans aPay
  have triple : g*a≤p :=
    (Nat.mul_le_mul_right a (gL.trans (Nat.le_mul_self L))).trans fourth
  have NPay : N≤p := by omega
  have head : g*((2*L+7)*N)≤3*(p*p) := by
    have degree : g*(2*L+7)≤3*p := calc
      _ ≤ L*(3*L) := Nat.mul_le_mul gL (by omega)
      _ = 3*a := by dsimp [a]; ring
      _ ≤ 3*p := Nat.mul_le_mul_left _ aPay
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul degree NPay
  have start : g*(24*(L*L)*(L*L))≤24*(p*p) := calc
    _ = 24*(g*(a*a)) := by dsimp [a]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul gPay fourth)
  have terminal : g*(2*N+2)≤2*(p*p) := calc
    _ ≤ p*(2*p) := Nat.mul_le_mul gPay (by omega)
    _ = _ := by ring
  have tail : g*(3*(L*L)*(2*N+1+3*(L*L)+2))≤3*(p*p) := calc
    _ = 3*(g*a*(2*N+1+3*a+2)) := by dsimp [a]; ring
    _ ≤ _ := Nat.mul_le_mul_left 3 (Nat.mul_le_mul triple (by
      have aBig : 100≤a := Nat.mul_le_mul big big
      dsimp [a] at aBig ⊢
      omega))
  have evenPay : g*(p+1)≤2*(p*p) := calc
    _ ≤ p*(2*p) := Nat.mul_le_mul gPay (by omega)
    _ = _ := by ring
  have leading : 4*(L*N*(N+1))≤L*(p*p) := by
    have seedRange : 2*N+1≤p := by omega
    have square := Nat.mul_le_mul seedRange seedRange
    have pair : 4*N*(N+1)≤p*p := by nlinarith only [square]
    nlinarith only [Nat.mul_le_mul_left L pair]
  have scale : L*(p*p)=g*(p*p)+(p*p) := calc
    _ = (g+1)*(p*p) := by rw [show g+1=L by dsimp [g]; omega]
    _ = _ := by ring
  change 8*g*(fixedDepthOddExtendedWidth L N+(p+1)) ≤ (g+512)*(p*p)
  have seed := Nat.mul_le_mul_left 4 (fixedDepthOddExtendedWidth_le_scaled big steady)
  change 4*(2*g*fixedDepthOddExtendedWidth L N) ≤
    4*(L*N*(N+1)+2*g*((2*L+7)*N+24*(L*L)*(L*L)+(2*N+2)+
      3*(L*L)*(2*N+1+3*(L*L)+2))) at seed
  nlinarith only [head,start,terminal,tail,evenPay,leading,scale,seed,Nat.zero_le (p*p)]

/-- Every positive factorial-paid field order has an exact ordinary
diagonal-one SDIRK tableau of this explicitly bounded width.
The inequality gives leading upper coefficient 1/8, without any field cardinality
or characteristic-zero hypothesis. The fourth-root depth is deliberately
coarse, and does not claim the sharper field correction. -/
theorem exists_paidExactSDIRK_leading {K : Type*} [Field K] (p : ℕ)
    (positive : 0<p) (paid : (p.factorial : K)≠0) :
    ∃ (s : ℕ) (A : Matrix (Fin s) (Fin s) K) (b : Fin s → K),
      8*fixedDepthLeadingScale p*s≤(fixedDepthLeadingScale p+512)*(p*p) ∧
      A.IsLowerTriangular ∧ (∀ i, A i i=1) ∧ HasOrder p A b ∧ ¬HasOrder (p+1) A b := by
  by_cases large : 20736≤p
  · let L := Nat.sqrt (Nat.sqrt p)
    let N := (p-1)/2-3*(L*L)
    let P := 2*N+1+6*(L*L)
    have outer : 144≤Nat.sqrt p := Nat.le_sqrt.mpr (by omega)
    have depth : 12≤L := Nat.le_sqrt.mpr (by omega)
    have fourth : (L*L)*(L*L)≤p := by
      have inner : L*L≤Nat.sqrt p := Nat.le_sqrt.mp le_rfl
      have squared : Nat.sqrt p*Nat.sqrt p≤p := Nat.le_sqrt.mp le_rfl
      exact (Nat.mul_le_mul inner inner).trans squared
    have payDepth : 144*(L*L)≤p :=
      (Nat.mul_le_mul_right (L*L) (Nat.mul_le_mul depth depth)).trans fourth
    have parity : P=p ∨ P+1=p := by dsimp [P,N]; omega
    have cap : P≤p := by omega
    have room : 12*(L*L)≤P := by omega
    have steady : fixedDepthFirstLoan L<N := by
      have sq : L≤L*L := Nat.le_mul_self L
      dsimp [fixedDepthFirstLoan,fixedDepthIndex,N]
      omega
    have target : (P.factorial : K)≠0 := by
      obtain ⟨m,eq⟩ := Nat.factorial_dvd_factorial cap
      intro zero
      exact paid (by rw [eq,Nat.cast_mul,zero,zero_mul])
    obtain ⟨A,b,lo,di,ord,exactOrder⟩ :=
      exists_paidFixedDepthOddExtension L N (by omega) steady room target
    have scale : fixedDepthLeadingScale p=L-1 := by
      unfold fixedDepthLeadingScale
      change max 1 (L-1)=L-1
      rw [max_eq_right (show 1≤L-1 by omega)]
    have widthBound : 8*fixedDepthLeadingScale p*(fixedDepthOddExtendedWidth L N+(p+1)) ≤
        (fixedDepthLeadingScale p+512)*(p*p) := by
      rw [scale]
      exact fixedDepthOddLarge_width (by omega) steady (by omega) cap fourth
    change HasOrder P A b at ord
    change ¬HasOrder (P+1) A b at exactOrder
    rcases parity with odd|even
    · rw [odd] at ord exactOrder
      have width : 8*fixedDepthLeadingScale p*fixedDepthOddExtendedWidth L N≤
          (fixedDepthLeadingScale p+512)*(p*p) :=
        (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans widthBound
      exact ⟨_,A,b,width,lo,di,ord,exactOrder⟩
    · have enough : HasOrder (p-2) A b := fun t ht => ord t (ht.trans (by omega))
      obtain ⟨A',b',lo',di',ord',exact'⟩ :=
        exists_paidSelectiveReflectedLift (by omega) enough paid lo di
      exact ⟨_,A',b',widthBound,lo',di',ord',exact'⟩
  · obtain ⟨s,A,b,ws,lo,di,ord,exactOrder⟩ := exists_paidExactFallback p positive paid
    have outer : Nat.sqrt p < 144 := Nat.sqrt_lt.mpr (by omega)
    have inner : Nat.sqrt (Nat.sqrt p) < 12 := Nat.sqrt_lt.mpr (by omega)
    have bounded : fixedDepthLeadingScale p≤12 :=
      max_le (by decide) ((Nat.sub_le _ _).trans inner.le)
    have budget : 8*fixedDepthLeadingScale p≤fixedDepthLeadingScale p+512 := by omega
    exact ⟨s,A,b,(Nat.mul_le_mul_left _ ws).trans (Nat.mul_le_mul_right _ budget),
      lo,di,ord,exactOrder⟩


/-- In particular the explicit multiplier is unbounded as the order
increases, so the preceding coefficient tends to 1/8. -/
theorem le_fixedDepthLeadingScale_of_pow {p d : ℕ} (room : (d+1)^4≤p) :
    d≤fixedDepthLeadingScale p := by
  have square : ((d+1)*(d+1))*((d+1)*(d+1))≤p := by
    rw [show ((d+1)*(d+1))*((d+1)*(d+1))=(d+1)^4 by ring]
    exact room
  have depth : d+1≤Nat.sqrt (Nat.sqrt p) := Nat.le_sqrt.mpr (Nat.le_sqrt.mpr square)
  exact (show d≤Nat.sqrt (Nat.sqrt p)-1 by omega).trans (le_max_right _ _)

end RKResearch.Certified.SDIRKReusableCohorts
