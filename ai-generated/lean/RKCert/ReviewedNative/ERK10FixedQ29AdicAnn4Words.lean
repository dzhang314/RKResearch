module

public import RKCert.ReviewedNative.ERK10FixedQ29AdicOrderAnn
public import RKCert.ReviewedNative.ERK10FixedQ29AdicWordD

@[expose] public section
namespace RKResearch.Certified.ERK10FixedQ29Adic.Physical
open Nonlinear Polynomial Matrix
open scoped BigOperators Ring
noncomputable section
set_option maxHeartbeats 540000
variable {R : Type*} [CommRing R]

def rawPair (g v : Site → R) : R := ∑ i, g i * v i
def rawWordPair (c a b : R) (v : Site → R) (k : Word) : R :=
  rawPair (fun i => wordInput c a b i k) v
def rawWordSilent (c a b : R) (v : Site → R) : Prop :=
  ∀ k, rawWordPair c a b v k=0

theorem rawPair_add (g h v : Site → R) :
    rawPair (fun i =>g i+h i) v=rawPair g v+rawPair h v := by
  simp only [rawPair,add_mul,Finset.sum_add_distrib]

theorem rawPair_smul (g v : Site → R) (s : R) :
    rawPair (fun i =>s*g i) v=s*rawPair g v := by
  simp only [rawPair,Finset.mul_sum,mul_assoc]

theorem rawPair_primitive (y w v : Site → R) (n : ℕ) :
    rawPair (fun i => w i*(y i)^n) v=rawMoment y w v n := rfl

theorem rawPair_WordW (c a b : R) (v : Site → R) (n : Word) (hn : n.val<4) :
    rawWordPair c a b v n=rawMoment (rawY c a b) (rawW c a b) v n.val := by
  have cases : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by
    have e : n.val=0 ∨ n.val=1 ∨ n.val=2 ∨ n.val=3 := by omega
    obtain h | h | h | h := e
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
  obtain rfl | rfl | rfl | rfl := cases <;>
    unfold rawWordPair rawPair rawMoment <;>
    apply Finset.sum_congr rfl <;> intro j _ <;>
    simp [wordInput,wordLine] <;> ring

theorem rawPair_WordU (c a b : R) (v : Site → R) :
    rawWordPair c a b v 4=rawMoment (rawY c a b) (rawU c a b) v 0 ∧
    rawWordPair c a b v 5=rawMoment (rawY c a b) (rawU c a b) v 1 := by
  constructor <;> unfold rawWordPair rawPair rawMoment <;>
    apply Finset.sum_congr rfl <;> intro j _ <;>
    simp [wordInput,wordLine,mul_comm]

def headN0 (c a b : R) : R := -4*b*headK c b
def headN1 (c a b : R) : R := -2-4*headK c b*(bOverA a b-cOverA c a)

theorem headN_affine (c a b y : R) (ha : IsUnit a) (hd : IsUnit (2*b-c))
    (hk : IsUnit (2*c-4*b)) :
    headN c a b y=headN0 c a b+headN1 c a b*y := by
  rw [head_normalN c a b y ha hd hk]
  have hs : a*bOverA a b=b := by
    unfold bOverA
    rw [mul_left_comm,Ring.mul_inverse_cancel _ ha,mul_one]
  have hy : a*(y*a⁻¹ʳ)=y := by rw [mul_left_comm,Ring.mul_inverse_cancel _ ha,mul_one]
  unfold normalN headN0 headN1
  linear_combination -4*headK c b*hs+
    (-2-4*headK c b*(bOverA a b-cOverA c a))*hy

theorem rawPair_wordZ (c a b : R) (v : Site → R)
    (ha : IsUnit a) (hd : IsUnit (2*b-c)) (hk : IsUnit (2*c-4*b)) :
    let W := rawMoment (rawY c a b) (rawW c a b) v
    let U := rawMoment (rawY c a b) (rawU c a b) v
    let n0 := headN0 c a b
    let n1 := headN1 c a b
    rawWordPair c a b v 7=W 4 + (-2*c)*W 3+c^2*W 2+(-n1)*U 2+
      (c*n1-n0)*U 1+(c*n0)*U 0 := by
  let y := rawY c a b
  let w := rawW c a b
  let u := rawU c a b
  let n0 := headN0 c a b
  let n1 := headN1 c a b
  change rawPair (fun i=>observerZ c a b (y i) (w i) (u i)) v=_
  have E (i : Site) : observerZ c a b (y i) (w i) (u i)=
      w i*(y i)^4+(-2*c)*(w i*(y i)^3)+c^2*(w i*(y i)^2)+
      (-n1)*(u i*(y i)^2)+(c*n1-n0)*(u i*(y i)^1)+(c*n0)*(u i*(y i)^0) := by
    unfold observerZ scalarM
    rw [headN_affine c a b _ ha hd hk]
    change _ = _
    unfold n0 n1
    ring
  simp only [E,rawPair_add,rawPair_smul,rawPair_primitive]
  rfl

theorem rawPair_wordG (c a b : R) (v : Site → R) :
    let W := rawMoment (rawY c a b) (rawW c a b) v
    let U := rawMoment (rawY c a b) (rawU c a b) v
    let d := (26:R)
    let h := 2-cOverA c a
    let i2 := (2:R)⁻¹ʳ
    rawWordPair c a b v 6=W 4+(-(d+3*c*i2))*W 3+
      (c^2*i2+3*c*d*i2)*W 2+(-d*c^2*i2)*W 1+
      h*U 2+(-h*(d+c))*U 1+(h*d*c)*U 0 := by
  let y := rawY c a b
  let w := rawW c a b
  let u := rawU c a b
  let d := (26:R)
  let h := 2-cOverA c a
  let i2 := (2:R)⁻¹ʳ
  change rawPair (fun i=>observerG c a (y i) (w i) (u i)) v=_
  have E (i : Site) : observerG c a (y i) (w i) (u i)=
      w i*(y i)^4+(-(d+3*c*i2))*(w i*(y i)^3)+
      (c^2*i2+3*c*d*i2)*(w i*(y i)^2)+(-d*c^2*i2)*(w i*(y i)^1)+
      h*(u i*(y i)^2)+(-h*(d+c))*(u i*(y i)^1)+(h*d*c)*(u i*(y i)^0) := by
    unfold observerG scalarL d h i2
    ring
  simp only [E,rawPair_add,rawPair_smul,rawPair_primitive]
  rfl

theorem rawAnn4_iff_words_of_units (c a b : R) (v : Site → R)
    (ha : IsUnit a) (hd : IsUnit (2*b-c)) (hk : IsUnit (2*c-4*b))
    (hL : IsUnit (2-cOverA c a+headN1 c a b)) :
    rawAnn c a b 4 v ↔ rawWordSilent c a b v := by
  have hZ := rawPair_wordZ c a b v ha hd hk
  have hG := rawPair_wordG c a b v
  have hU := rawPair_WordU c a b v
  dsimp only at hZ hG
  constructor
  · intro h k
    have W0 := h.1 0 (by decide)
    have W1 := h.1 1 (by decide)
    have W2 := h.1 2 (by decide)
    have W3 := h.1 3 (by decide)
    have W4 := h.1 4 (by decide)
    have U0 := h.2 0 (by decide)
    have U1 := h.2 1 (by decide)
    have U2 := h.2 2 (by decide)
    fin_cases k
    · exact (rawPair_WordW c a b v 0 (by decide)).trans W0
    · exact (rawPair_WordW c a b v 1 (by decide)).trans W1
    · exact (rawPair_WordW c a b v 2 (by decide)).trans W2
    · exact (rawPair_WordW c a b v 3 (by decide)).trans W3
    · exact hU.1.trans U0
    · exact hU.2.trans U1
    · change rawWordPair c a b v 6=0
      simpa only [W1,W2,W3,W4,U0,U1,U2,mul_zero,add_zero] using hG
    · change rawWordPair c a b v 7=0
      simpa only [W2,W3,W4,U0,U1,U2,mul_zero,add_zero] using hZ
  · intro h
    have W0 : rawMoment (rawY c a b) (rawW c a b) v 0=0 :=
      (rawPair_WordW c a b v 0 (by decide)).symm.trans (h 0)
    have W1 : rawMoment (rawY c a b) (rawW c a b) v 1=0 :=
      (rawPair_WordW c a b v 1 (by decide)).symm.trans (h 1)
    have W2 : rawMoment (rawY c a b) (rawW c a b) v 2=0 :=
      (rawPair_WordW c a b v 2 (by decide)).symm.trans (h 2)
    have W3 : rawMoment (rawY c a b) (rawW c a b) v 3=0 :=
      (rawPair_WordW c a b v 3 (by decide)).symm.trans (h 3)
    have U0 := hU.1.symm.trans (h 4)
    have U1 := hU.2.symm.trans (h 5)
    rw [h 6,W1,W2,W3,U0,U1] at hG
    rw [h 7,W2,W3,U0,U1] at hZ
    have U2 : rawMoment (rawY c a b) (rawU c a b) v 2=0 := by
      apply hL.mul_left_cancel
      linear_combination hZ-hG
    have W4 : rawMoment (rawY c a b) (rawW c a b) v 4=0 := by
      rw [U2] at hZ
      simpa only [mul_zero,add_zero] using hZ.symm
    constructor
    · intro n hn
      interval_cases n <;> assumption
    · intro n hn
      have hN : n≤2 := by omega
      interval_cases n <;> assumption

section Actual
variable (ρ : R→+*F) [IsLocalHom ρ] (c a b : R)
variable (hc : ρ c=2) (ha : ρ a=11) (hb : ρ b=20)
include ρ hc ha hb

theorem actual_word_ann_units :
    IsUnit a ∧ IsUnit (2*b-c) ∧ IsUnit (2*c-4*b) ∧
    IsUnit (2-cOverA c a+headN1 c a b) := by
  have uHa : IsUnit a := by
    apply IsUnit.of_map ρ
    rw [ha]
    decide +kernel
  have uD : IsUnit (2*b-c) := by
    apply IsUnit.of_map ρ
    rw [map_sub,map_mul,map_ofNat,hc,hb]
    decide +kernel
  have uK : IsUnit (2*c-4*b) := by
    apply IsUnit.of_map ρ
    rw [map_sub,map_mul,map_mul,map_ofNat,map_ofNat,hc,hb]
    decide +kernel
  have uL : IsUnit (2-cOverA c a+headN1 c a b) := by
    apply IsUnit.of_map ρ
    simp only [headN1,cOverA,bOverA,headK,map_add,map_sub,map_neg,map_mul,
      map_ofNat,map_ringInverse,hc,ha,hb,Ring.inverse_eq_inv]
    decide +kernel
  exact ⟨uHa,uD,uK,uL⟩

theorem actual_ann4_iff_words (v : Site → R) :
    rawAnn c a b 4 v ↔ rawWordSilent c a b v := by
  obtain ⟨uA,uD,uK,uL⟩ := actual_word_ann_units ρ c a b hc ha hb
  exact rawAnn4_iff_words_of_units c a b v uA uD uK uL

variable (hp : (decic R).eval c=0)
include hp

/-- A vector in the actual grade-four kernel is determined by its three
latest reverse components. The prefix minor is paid before any division. -/
theorem actual_ann4_tail_injective (v : Site → R) (h : rawAnn c a b 4 v)
    (hTail : ∀ j : Site, 8≤j.val → v j=0) : v=0 := by
  let emb : Fin 8→Site := Fin.castLE (by decide)
  let s : Fin 8→R := fun j=>v (emb j)
  let M := leadWords (wordInput c a b) 8 (by decide)
  have e : extendLeading s=v := by
    funext j
    unfold extendLeading
    split
    · congr
    · exact (hTail j (by omega)).symm
  have hW := (actual_ann4_iff_words ρ c a b hc ha hb v).mp h
  have hS : s ᵥ* M=0 := by
    funext j
    have h := hW j
    unfold rawWordPair rawPair at h
    rw [←e] at h
    simp_rw [mul_comm (wordInput c a b _ _)] at h
    rw [sum_extendLeading (by decide : 8≤11)] at h
    exact h
  have hd := actual_lead_paid ρ c a b hp hc ha hb 8 (by decide)
  have ss : s=0 := by
    have t := congrArg (fun q : Fin 8→R => q ᵥ* M⁻¹) hS
    rw [Matrix.vecMul_vecMul,Matrix.mul_nonsing_inv _ hd,Matrix.vecMul_one,
      Matrix.zero_vecMul] at t
    exact t
  rw [←e,ss]
  funext j
  unfold extendLeading
  split <;> rfl

end Actual
end
end RKResearch.Certified.ERK10FixedQ29Adic.Physical

#print axioms RKResearch.Certified.ERK10FixedQ29Adic.Physical.rawAnn4_iff_words_of_units
#print axioms RKResearch.Certified.ERK10FixedQ29Adic.Physical.actual_ann4_iff_words
#print axioms RKResearch.Certified.ERK10FixedQ29Adic.Physical.actual_ann4_tail_injective
