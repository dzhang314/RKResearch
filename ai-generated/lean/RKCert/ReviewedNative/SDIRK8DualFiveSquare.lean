module

public import RKCert.ReviewedNative.SDIRK8DualFivePaid
public import RKCert.ReviewedNative.GradedSuffixColumnSum
public import RKCert.ReviewedNative.SDIRK8ReflectedFiveMoments
public import RKCert.ReviewedNative.SDIRK8SignedCover
public import RKCert.ReviewedNative.FiveSiteCardinalSquare

@[expose] public section
namespace RKResearch.Certified.Graded.RearRead
open GradedPathHeight GradedPathHeight.Words ShiftedWords CubicReads FiveSiteCardinal
open scoped BigOperators Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K} {D : Profile (edgeMatrix A g) b 7}

/-- A pure *ordinary* quadratic representative of the signed defect
would force the reflected five-site square to vanish. Only the two
already live endpoint weights are cancelled. -/
theorem represented_suffix_square (o : HasOrder 8 A b) (width : s≤10) (low : A.IsLowerTriangular)
    (nz : g≠0) (hd : ∀ i,A i i=g) (u : Fin 5→Fin s) (sing : ∀ j,D.Alone (7-j.val) (u j))
    {q : Fin s→K} (pure : q∈zeroSpace A 2) (norm : ∀ i,b i*q i=signedSecond A b i) :
    squareRead (fun j=>1-nodes A (u j)) (FivePrefix.M g) (g^2) (firstQuadratic g (1-nodes A (u 1)))=0 := by
  let V:=fw (edgeMatrix A g) 3 (1:Fin s→K)
  let m:=fun j=>40320*(b (u j)*V (u j))
  let c:=fun j=>1-nodes A (u j)
  let d:=fun j=>q (u j)
  have all:=cover_full o width low nz hd D
  have support : D.Col 3 V:=D.col_power (D.all_col 1) 3
  have pay (x : Fin s→K) : ∑ i,m i*x (u i)=40320*((fun j=>b j*x j) ⬝ᵥ V):=by
    rw [D.five_suffix_sum u sing all support,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (40320*(b (u i)*V (u i)))*x (u i)=_
    ring
  have mass {k : ℕ} (hk : k≤4) : moment m c k=FivePrefix.M g k:=
    (pay (fun i=>(1-nodes A i)^k)).trans (actual_suffix_moments o g hk)
  have zero {k : ℕ} (hk : k≤2) : moment (fun i=>m i*d i) c k=0:=by
    have chi:=pay (fun i=>q i*(1-nodes A i)^k)
    have z:=actual_dual_linear o g norm hk
    change (∑ j,m j*d j*(c j)^k)=0
    simp only [mul_assoc]
    change (∑ j,m j*(q (u j)*(1-nodes A (u j))^k))=0
    rw [chi]
    rw [show (fun i=>b i*(q i*(1-nodes A i)^k))=(fun i=>b i*q i*(1-nodes A i)^k) from
      funext (fun _=>(mul_assoc ..).symm),z,mul_zero]
  have sq : ∑ j,m j*(d j)^2=0:=
    (pay (fun i=>(q i)^2)).trans (by rw [actual_dual_square o g pure,mul_zero])
  have sink:=top_sink D all (sing 0).2.1
  have one:=before_top_only o width low nz hd D all (sing 0) (sing 1).2.1
  have live:=sink_data o width low g nz hd sink
  have nu:=neighbor_live o width low g nz hd sink one
  have d0 : d 0=g^2:=by
    apply mul_left_cancel₀ live.1
    exact (norm _).trans ((second_at_sink sink g (hd _) live.2).trans (mul_comm ..))
  have d1 : d 1=firstQuadratic g (c 1):=by
    apply mul_left_cancel₀ nu.2
    rw [show b (u 1)*d 1=signedSecond A b (u 1) from norm _,second_at_neighbor o width low g nz hd sink one]
    dsimp only [c,firstQuadratic,headBeta]
    ring
  have ident:=square_zero m c d (zero (by decide)) (zero (by decide)) (zero (by decide)) sq
  rw [d0,d1] at ident
  change squareRead c (FivePrefix.M g) (g^2) (firstQuadratic g (c 1))=0
  unfold squareRead readCorner readFour at ident ⊢
  simpa only [mass (k:=0) (by decide),mass (k:=1) (by decide),mass (k:=2) (by decide),
    mass (k:=3) (by decide),mass (k:=4) (by decide)] using ident

end RKResearch.Certified.Graded.RearRead
