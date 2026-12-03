module

public import RKCert.ReviewedNative.SDIRK8OrdinaryShallowScale
public import RKCert.ReviewedNative.GradedPathHeightMarkedWords

@[expose] public section
namespace RKResearch.Certified.Graded.FrontRead
open ShiftedWords CubicReads RearRead GradedPathHeight.Words
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b e : Fin (s+1)→K} {g : K}

def donorP (g t : K) := t^2-2*g*t-g^2
def sourceEll (g t : K) := (4*g-t)*donorP g t+4*g^2*t

omit [CharZero K] in
theorem three_shift (A : Matrix (Fin (s+1)) (Fin (s+1)) K) (g : K) :
    hop A g (hop A g (shift A g))=fw (edgeMatrix A g) 3 1 := by
  let N:=edgeMatrix A g
  have e : fw N 1 (fw N 1 (fw N 1 (1:Fin (s+1)→K)))=fw N 3 1:=by rw [fw_fw,fw_fw]
  rw [←first_hop A g]
  simpa only [fw,pow_one,hop,mat_apply] using e

/-- The full, genuine column from the source is a cubic abscissa
polynomial plus N³1 and its own source correction. No tap is divided out. -/
theorem source_edge_read (o : HasOrder 8 A b) (w : s+1≤10) (low : A.IsLowerTriangular)
    (nz : g≠0) (hd : ∀ i,A i i=g) (source : D2 A=g^2 • e) (center : ∀ i,shift A g i*e i=0)
    (i : Fin (s+1)) : 4*g^2*hop A g e i=
      6*fw (edgeMatrix A g) 3 1 i+sourceEll g (shift A g i)+4*g^3*e i := by
  let h:=shift A g
  let M:=hop A g
  have de:=shifted_defect A g i
  rw [source] at de
  change g^2*e i=g^2+2*g*h i+2*M h i-h i^2 at de
  have cub:=congrFun (recenter A g (physical_identities o w low g nz hd).2) i
  change 2*M (h^2) i=M (M h) i+h i*M h i at cub
  have old:=actual_shifted_hop_defect A g i
  change M (D2 A) i=g^2*h i+2*g*M h i+2*M (M h) i-M (h^2) i at old
  rw [source,map_smul] at old
  change g^2*M e i=g^2*h i+2*g*M h i+2*M (M h) i-M (h^2) i at old
  rw [←three_shift]
  change 4*g^2*M e i=6*M (M h) i+((4*g-h i)*(h i^2-2*g*h i-g^2)+4*g^2*h i)+4*g^3*e i
  linear_combination 4*old-2*cub+(h i-4*g)*de-g^2*(center i)

end RKResearch.Certified.Graded.FrontRead
