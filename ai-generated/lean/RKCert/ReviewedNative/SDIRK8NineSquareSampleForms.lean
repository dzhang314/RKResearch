module

public import RKCert.ReviewedNative.MarkedNineSixSlots
public import RKCert.ReviewedNative.QuinticCofactorSamples
public import RKCert.ReviewedNative.SDIRK8NinePackedMomentReads

@[expose] public section

/-! Finite coefficient circuits for the seven square samples and ten Bézout
samples. Products are formed with the missing late factor omitted at each
singleton, never with division by a sampled mass. -/
namespace RKResearch.Certified.QuadraticPackedRead
open IntegerPolyRootReplay MarkedQuadrature MarkedQuadrature.NineFit SixAffineProducts
open scoped BigOperators

def multForm (L : Law) (x : ℤ) (a : Fin 9) (c : Fin 9→Form) (k : ℕ) (i : Fin 9) : Form:=
  prod L (prod L (minus (c i) (c a)) (powAt L (c i) k))
    (if i∈late then castP [1] else powAt L (openForm L x i) 2)

def sampleSum (L : Law) (e u d m n : Fin 9→Form) (t : ℤ) : Form:=
  massSum 9 (fun i=>prod L (e i) (massProd L 6 (fun j=>
    together (choose u m (slots i j)) (smul t (choose d n (slots i j))))))

def vectorSample {n : ℕ} (q : Fin n→Form) (t : ℤ) : Form:=
  massSum n (fun j=>smul (t^j.val) (q j))

def twoProducts (L : Law) (a b : Fin 5→Form) (v w : Fin 6→Form) (t : ℤ) : Form:=
  together (prod L (vectorSample a t) (vectorSample v t)) (prod L (vectorSample b t) (vectorSample w t))

variable {K : Type*} [Field K] [CharZero K]

theorem multForm_val (L : Law) (x : ℤ) (a : Fin 9) (c : Fin 9→Form) (k : ℕ) (i : Fin 9) (g z : K) (h : holds L g z) :
    val (multForm L x a c k i) g z=multiplier a (fun j=>val (c j) g z) (fun j=>val (openForm L x j) g z) k i := by
  unfold multForm multiplier
  rw [prod_val _ _ _ _ _ h,prod_val _ _ _ _ _ h,minus_val,powAt_val _ _ _ _ _ h]
  by_cases inLate : i∈late
  · rw [ite_eq_left inLate,ite_eq_left inLate,castP_val]
    simp [eval]
  · rw [ite_eq_right inLate,ite_eq_right inLate,powAt_val _ _ _ _ _ h]

omit [CharZero K] in
theorem choose_val (u m : Fin 9→Form) (s : Slot) (g z : K) :
    val (choose u m s) g z=choose (fun i=>val (u i) g z) (fun i=>val (m i) g z) s := by cases s <;> rfl

theorem sampleSum_val (L : Law) (e u d m n : Fin 9→Form) (t : ℤ) (g z : K) (h : holds L g z) :
    val (sampleSum L e u d m n t) g z=SixAffineProducts.read (fun i=>val (e i) g z)
      (fun i j=>choose (fun s=>val (u s) g z) (fun s=>val (m s) g z) (slots i j))
      (fun i j=>choose (fun s=>val (d s) g z) (fun s=>val (n s) g z) (slots i j)) (t:K) := by
  simp only [sampleSum,massSum_val,prod_val _ _ _ _ _ h,massProd_val _ _ _ _ _ h,together_val,
    smul_val,choose_val,SixAffineProducts.read]

theorem vectorSample_val {n : ℕ} (q : Fin n→Form) (t : ℤ) (g z : K) :
    val (vectorSample q t) g z=powerAt (fun i=>val (q i) g z) (t:K) := by
  unfold vectorSample powerAt
  rw [massSum_val]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_val,Int.cast_pow,mul_comm]

theorem twoProducts_val (L : Law) (a b : Fin 5→Form) (v w : Fin 6→Form) (t : ℤ) (g z : K) (h : holds L g z) :
    val (twoProducts L a b v w t) g z=
      powerAt (fun i=>val (a i) g z) (t:K)*powerAt (fun i=>val (v i) g z) (t:K)+
      powerAt (fun i=>val (b i) g z) (t:K)*powerAt (fun i=>val (w i) g z) (t:K) := by
  simp only [twoProducts,together_val,prod_val _ _ _ _ _ h,vectorSample_val]

end RKResearch.Certified.QuadraticPackedRead
