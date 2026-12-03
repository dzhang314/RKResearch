module

public import RKCert.ReviewedNative.SDIRK8SourceColumnTransport
public import RKCert.ReviewedNative.SDIRK8DualFivePaid
public import RKCert.ReviewedNative.SDIRK8FivePrefixMoments

@[expose] public section
namespace RKResearch.Certified.Graded.FrontRead
open ShiftedWords CubicReads RearRead GradedPathHeight.Words
open scoped BigOperators Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b e : Fin (s+1)→K} {g : K}

def sourceSignal (A : Matrix (Fin (s+1)) (Fin (s+1)) K) (g : K) (i : Fin (s+1)) :=
  6*fw (edgeMatrix A g) 3 1 i+sourceEll g (shift A g i)

/-- Two original nonlinear order equations. Squaring takes place only
after identifying the ordinary pure source column, never on a signed row. -/
theorem source_square_moments (o : HasOrder 8 A b) (w : s+1≤10) (low : A.IsLowerTriangular)
    (nz : g≠0) (hd : ∀ i,A i i=g) (source : D2 A=g^2 • e) (pure : e∈zeroSpace A 2)
    (center : ∀ i,shift A g i*e i=0) (silent : ∀ i,b i*e i=0) :
    ∀ f∈treeSpace A 1,∑ i,b i*(sourceSignal A g i)^2*f i=0 := by
  let v:=hop A g e
  have a : v∈zeroSpace A 3:=FivePrefix.hop_zero A g pure
  have sq : v*v∈zeroSpace A 6:=zeroSpace_mul a a
  have paid:=mem_silent.mp (weighted_silent o (by decide : 6+1+1≤8) sq)
  have localRead (i) : b i*(sourceSignal A g i)^2=(4*g^2)^2*(b i*(v*v) i):=by
    by_cases hit : e i=0
    · have cal:=source_edge_read o w low nz hd source center i
      rw [hit,mul_zero,add_zero] at cal
      change 4*g^2*v i=sourceSignal A g i at cal
      rw [←cal]
      change b i*(4*g^2*v i)^2=(4*g^2)^2*(b i*(v i*v i))
      ring
    · have z: b i=0:=(mul_eq_zero.mp (silent i)).resolve_right hit
      rw [z,zero_mul,zero_mul,mul_zero]
  intro f mem
  have e0:=paid f mem
  change ∑ i,(b i*(v*v) i)*f i=0 at e0
  calc
    ∑ i,b i*(sourceSignal A g i)^2*f i=
        (4*g^2)^2*∑ i,(b i*(v*v) i)*f i:=by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _=>by rw [localRead,mul_assoc])
    _=0:=by rw [e0,mul_zero]

end RKResearch.Certified.Graded.FrontRead
