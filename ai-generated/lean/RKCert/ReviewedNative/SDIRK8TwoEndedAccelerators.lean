module

public import RKCert.ReviewedNative.SDIRK8FixedSecondFeed
public import RKCert.ReviewedNative.SDIRK8SignedSecondCarrier
public import RKCert.ReviewedNative.GradedPathAcceleratedCombos

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.Accelerated
open GradedPathHeight GradedPathHeight.Profile ShiftedWords CubicReads RearRead
open scoped Matrix
variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]

def slope (g t : K) := g^2*(3*t-2*g)

def high (A : Matrix I I K) (g t : K) :=
  let N:=edgeMatrix A g
  let h:=N *ᵥ (1:I→K)
  combination (slope g t) (feedCoefficient g t)
    (fun i=>(nodes A i-(g+t))*h i) (N *ᵥ h)

def low (A : Matrix I I K) (b : I→K) (g t : K) :=
  let M:=reverseStep A g
  combination (slope g t) (feedCoefficient g t)
    (fun i=>M b i*((1-nodes A i)-(g+t))) (M (M b))

variable [CharZero K] {s : ℕ} {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K}

theorem high_support {H : ℕ} (o : HasOrder 8 A b) (w : s+1≤10) (lo : A.IsLowerTriangular)
    (g : K) (ng : g≠0) (hd : ∀k,A k k=g) (D : Profile (edgeMatrix A g) b H) {z j i}
    (src : D.Alone 0 z) (head : D.Alone 1 j) (second : D.Alone 2 i)
    (arr1 : Arrives (edgeMatrix A g) 1 j) (arr2 : Arrives (edgeMatrix A g) 2 i) :
    D.Col 3 (high A g (nodes A j-g)) := by
  let t:=nodes A j-g
  let N:=edgeMatrix A g
  let h:=N *ᵥ (1:Fin (s+1)→K)
  have hval (k : Fin (s+1)) : h k=nodes A k-g:=by
    change (edgeMatrix A g *ᵥ 1) k=nodes A k-g
    rw [←shift_is_first_power]
    change nodes A k-g*1=_
    rw [mul_one]
  have h1 : D.Col 1 h:=by simpa only [h,pow_one] using D.col_power (D.all_col (1:Fin (s+1)→K)) 1
  have h2 : D.Col 2 (N *ᵥ h):=by simpa only [pow_one] using D.col_power h1 1
  have mark : D.Col 2 (fun k=>(nodes A k-(g+t))*h k):=by
    apply D.mark_col h1
    intro k ak lev
    rw [head.2.2 k ak lev]
    dsimp only [t]
    ring
  obtain ⟨_,clock,res⟩:=fixed_second_feed o w lo g ng hd D src head second.1 second.2.1 arr1 arr2
  change nodes A i-g=2*t at clock
  change N i j*feedCoefficient g t=2*g^2*t*(3*t-2*g) at res
  apply D.advance_col second mark h2
  change slope g t*((nodes A i-(g+t))*h i)=feedCoefficient g t*(N *ᵥ h) i
  rw [D.next_site_read head second.1 second.2.1 h1,hval j,hval i]
  change slope g t*((nodes A i-(g+t))*(nodes A i-g))=feedCoefficient g t*(N i j*t)
  rw [clock,show nodes A i-(g+t)=t by linear_combination clock]
  unfold slope
  linear_combination -t*res

end RKResearch.Certified.Graded.DepthEight.Accelerated
