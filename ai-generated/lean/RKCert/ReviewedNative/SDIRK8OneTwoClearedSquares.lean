module

public import RKCert.ReviewedNative.SDIRK8OneTwoMassPencil
public import RKCert.ReviewedNative.FiveProductClear

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Squared
open CubicReads RearRead FrontRead ClockPolynomialMoments GradedPathHeight GradedPathHeight.Profile
open GradedPathHeight.Words ShiftedWords FiveProductClear
open scoped BigOperators Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin (s+1)) (Fin (s+1)) K}
variable {b : Fin (s+1)→K} {g : K}

def fixedSquare (g : K) (k : ℕ) :=
  40320^2*integral (squareCoeffs g) k+
    12*40320*∑ i,(nu g i)*(x g i)^k*cubicTap g (x g i)

theorem physical_square_split (o : HasOrder 8 A b) (w : s+1≤10) (low : A.IsLowerTriangular)
    (nz : g≠0) (hd : ∀ i,A i i=g) (short : ∀ i,¬Steps (edgeMatrix A g) b 8 i)
    {z u v k l : Fin (s+1)} (src : (forwardProfile short).Alone 0 z)
    (one : (forwardProfile short).PairAt 1 u v) (dOne : nodes A u≠nodes A v)
    (two : (forwardProfile short).PairAt 2 k l) (dTwo : nodes A k≠nodes A l)
    (tail : Fin 5→Fin (s+1)) (sing : ∀ j,(forwardProfile short).Alone (7-j.val) (tail j))
    {j : ℕ} (lim : j≤1) :
    fixedSquare g j+36*∑ i,(x g i)^j*b (tail i)*(40320*suffixTriple A g (tail i))^2=0 := by
  let D:=forwardProfile short
  let V:=suffixTriple A g
  let C:=nodes A
  let L:=cubicTap g
  obtain ⟨_,sy,mass,_⟩:=true_five_local_bank o w low nz hd tail sing
  have X (i) : C (tail i)=x g i:=by dsimp only [x,C];linear_combination -(sy i)
  have read:=first_two_square_moments o w low nz hd short src one dOne two dTwo tail sing
  have sq : (∑ i,b i*(sourceSignal A g i)^2*(C i)^j)=0:=by
    have jj : j=0 ∨ j=1:=by omega
    rcases jj with rfl|rfl
    · simpa only [pow_zero,mul_one] using read.1
    · simpa only [pow_one] using read.2.2
  have split : (∑ i,b i*C i^j*(L (C i))^2)+12*∑ i,b i*(C i^j*L (C i))*V i+
      36*∑ i,(b i*C i^j*V i)*V i=0:=by
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Eq.trans _ sq
    apply Finset.sum_congr rfl
    intro i _
    change _=b i*(6*V i+sourceEll g (C i-g*1))^2*C i^j
    dsimp only [L,cubicTap]
    ring
  have integ : (∑ i,b i*C i^j*(L (C i))^2)=integral (squareCoeffs g) j:=by
    simpa only [square_horner,C,L] using true_integral o.hasQuadratureOrder (squareCoeffs g)
      (k:=j) (by dsimp [squareCoeffs];omega)
  have cross:=read_original_suffix o w low nz hd tail sing b (fun i=>C i^j*L (C i))
  change (∑ i,suffixMass A g b tail i*(C (tail i)^j*L (C (tail i))))=
    40320*(∑ i,(b i*(C i^j*L (C i)))*V i) at cross
  rw [mass] at cross
  simp only [X] at cross
  have all:=cover_full o w low nz hd D
  have col : D.Col 3 V:=D.col_power (D.all_col 1) 3
  have vsite:=D.five_suffix_sum tail sing all col (fun i=>b i*C i^j*V i)
  change (∑ i,(b i*C i^j*V i)*V i)=∑ i,(b (tail i)*C (tail i)^j*V (tail i))*V (tail i) at vsite
  simp only [X] at vsite
  rw [integ,vsite] at split
  have cv : (∑ i,nu g i*x g i^j*L (x g i))=40320*∑ i,(b i*(C i^j*L (C i)))*V i:=by
    simpa only [mul_assoc] using cross
  have fac : (∑ i,(x g i)^j*b (tail i)*(40320*V (tail i))^2)=
      40320^2*∑ i,(b (tail i)*x g i^j*V (tail i))*V (tail i):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  change 40320^2*integral (squareCoeffs g) j+12*40320*(∑ i,nu g i*x g i^j*L (x g i))+36*_ =0
  rw [cv,show (∑ i,(x g i)^j*b (tail i)*(40320*suffixTriple A g (tail i))^2)=_ from fac]
  linear_combination 40320^2*split

theorem first_two_cleared_squares (o : HasOrder 8 A b) (w : s+1≤10) (low : A.IsLowerTriangular)
    (nz : g≠0) (hd : ∀ i,A i i=g) (short : ∀ i,¬Steps (edgeMatrix A g) b 8 i)
    {z u v k l : Fin (s+1)} (src : (forwardProfile short).Alone 0 z)
    (one : (forwardProfile short).PairAt 1 u v) (dOne : nodes A u≠nodes A v)
    (two : (forwardProfile short).PairAt 2 k l) (dTwo : nodes A k≠nodes A l)
    (tail : Fin 5→Fin (s+1)) (sing : ∀ j,(forwardProfile short).Alone (7-j.val) (tail j)) :
    let B:=nodes A k*nodes A l
    ∀ j,j≤1→form (mFit g B) (fun i=>earlyQuartic g (sumA.value g) B (x g i)) (nu g) (x g) (fixedSquare g j) j=0 := by
  let B:=nodes A k*nodes A l
  obtain ⟨_,mass⟩:=actual_mass_pencil o w low nz hd short src one dOne two dTwo tail sing
  have nu0:=(true_five_local_bank o w low nz hd tail sing).2.2.1
  have n (i) : nu g i=b (tail i)*(40320*suffixTriple A g (tail i)):=by
    have e:=congrFun nu0 i
    change 40320*(b (tail i)*suffixTriple A g (tail i))=nu g i at e
    linear_combination -e
  change ∀ j : ℕ,j≤1→form (mFit g B) (fun i=>earlyQuartic g (sumA.value g) B (x g i)) (nu g) (x g) (fixedSquare g j) j=0
  intro j lim
  exact clear_square (mFit g B) _ _ (fun i=>b (tail i)) _ _ _ j (fun i=>(mass i).symm) n
    (physical_square_split o w low nz hd short src one dOne two dTwo tail sing lim)

end RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Squared
