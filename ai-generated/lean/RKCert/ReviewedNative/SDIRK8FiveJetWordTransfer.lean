module

public import RKCert.ReviewedNative.SDIRK8OrdinaryFiveBankSquare
public import RKCert.ReviewedNative.SDIRK8SignedFiveBankSquare
public import RKCert.ReviewedNative.GradedFiveJetWords
public import RKCert.ReviewedNative.SDIRK8SignedFirstFeedMoment
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.Square
open GradedPathHeight GradedPathHeight.Decorations ShiftedWords Bilateral CubicReads FrontRead RearRead TwoSiteSquare
open scoped Matrix BigOperators
variable {K : Type*} [Field K] {s : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K} {g : K}

omit [Field K] in
theorem jet_eq {T U : Jet K} (p : T.m=U.m) (q : T.y0=U.y0) (r : T.y1=U.y1) : T=U:=by
  cases T;cases U;congr

theorem forward_two (A : Matrix (Fin (s+1)) (Fin (s+1)) K) (g : K) :
    column (edgeMatrix A g) (nodes A) twoHop 1=ordinaryY A g := by
  simp only [twoHop,column,step,Words.fw,pow_one]
  change hop A g (hop A g 1)=_
  rw [first_hop]

theorem signed_two (A : Matrix (Fin (s+1)) (Fin (s+1)) K) (b : Fin (s+1)→K) (g : K) :
    covector (edgeMatrix A g) (nodes A) twoHop b=signedY A b g := by
  simp only [twoHop,covector,costep,row_one_is_step,signedY]

theorem early_exact (F : Frame A b g) :
    Fjet (Decorations.read (edgeMatrix A g) (nodes A) b) g (nodes A F.five)=earlyJet F := by
  let N:=edgeMatrix A g
  let c:=nodes A
  apply jet_eq
  · funext n
    change Fread (Decorations.read N c b) (c F.five) _=_
    rw [Fread_actual]
    change (∑ i,early F i*column N c (List.replicate n (some g)) 1 i)=_
    apply Finset.sum_congr rfl
    intro i _
    rw [column_marks]
    change early F i*((c i-g)^n*1)=early F i*(1:K)*(c i-g*1)^n
    ring
  · change Fread (Decorations.read N c b) (c F.five) twoHop=_
    rw [Fread_actual,forward_two]
    rfl
  · change Fread (Decorations.read N c b) (c F.five) (twoHop++[some g])=_
    rw [Fread_actual,column_append,forward_two]
    apply Finset.sum_congr rfl
    intro i _
    change early F i*((c i-g)*ordinaryY A g i)=(c i-g*1)*(early F i*ordinaryY A g i)
    ring

theorem late_exact (F : Frame A b g) :
    Rjet (Decorations.read (edgeMatrix A g) (nodes A) b) g (nodes A F.two)=lateJet F := by
  let N:=edgeMatrix A g
  let c:=nodes A
  have reflect (i) : rearShift A g i= -(c i-(1-g)):=by unfold rearShift;dsimp only [c];ring
  apply jet_eq
  · funext n
    change (-1)^n*Rread (Decorations.read N c b) (c F.two) (List.replicate n (some (1-g)))=_
    rw [Rread_actual]
    change (-1)^n*(∑ i,covector N c (List.replicate n (some (1-g))) b i*late F i)=_
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [row_marks,reflect]
    rw [show -(c i-(1-g))=(-1)*(c i-(1-g)) by ring,mul_pow]
    ring
  · change Rread (Decorations.read N c b) (c F.two) twoHop=_
    rw [Rread_actual,signed_two]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  · change -Rread (Decorations.read N c b) (c F.two) ([some (1-g)]++twoHop)=_
    rw [Rread_actual]
    change -(∑ i,covector N c ([some (1-g)]++twoHop) b i*late F i)=_
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change -(covector N c twoHop b i*(c i-(1-g))*late F i)=_
    rw [signed_two,reflect]
    ring

end RKResearch.Certified.Graded.IntegralWord.Delayed.Square
