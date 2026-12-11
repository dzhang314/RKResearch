module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2SideRightZero
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Transfer the side-pair zero to the combined actual suffix.
When R₂ is zero the unmarked third pair is zero; there is no
claim about the normalized fourth pair in that branch. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2SideZero
open Polynomial SmallProjectiveCubicCut ArchiveQ0 NormalizedTable
open VerticalCenter2Model VerticalCenter2Deck VerticalCenter2Suffix
open VerticalCenter2Cross VerticalCenter2Row0
open ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ReducedDeck

variable {R S : Type*} [CommRing R] [CommRing S]

omit [CommRing R] in
private theorem pair_eq (p q : Pair R) (x : p.x=q.x) (z : p.z=q.z) : p=q := by
  cases p
  cases q
  simp_all

private theorem four_raw (g u v : R) (r : Fin 4→R) :
    reducedClockDeck g u v r 4=row0P4 g u v (r 0) (r 1) := by
  change reducedMiddle g u v r false=_
  have e : reducedFrontWedge g u r=reducedFrontWedge g u ![r 0,r 1,0,0] := rfl
  simp only [row0P4,reducedMiddle,reducedRightRead,e]

private theorem scale_four (g u v s x y : R) :
    row0P4 g u v (s*x) (s*y)=archiveScalePair s (row0P4 g u v x y) := by
  apply pair_eq <;>
    simp [row0P4,reducedMiddle,reducedRightRead,rightCross,ExteriorPencil.contract,
      reducedFrontWedge,subKernel,scaleKernel,archiveScalePair] <;> ring

private theorem map_four (f : R→+*S) (g u v x y : R) :
    archiveMapPair f (row0P4 g u v x y)=row0P4 (f g) (f u) (f v) (f x) (f y) := by
  have e : (fun j=>f ((![x,y,0,0]:Fin 4→R) j))=(![f x,f y,0,0]:Fin 4→S) := by
    funext j
    fin_cases j <;> simp
  unfold row0P4
  rw [reduced_middle_map,e]

private theorem divX_pair_multiply (p : Pair R[X]) :
    divXPair (archiveScalePair (X:R[X]) p)=p := by
  have shift (q : R[X]) : (X*q).divX=q := by
    ext j
    rw [coeff_divX,coeff_X_mul]
  cases p
  simp only [divXPair,archiveScalePair,shift]

private theorem exact_four_read (G : R[X]) (a u : R) (origin : G.eval 0=a)
    (h0 : archiveRawNormalizedR a u (2:R) 0=0)
    (h1 : archiveRawNormalizedR a u (2:R) 1=0) :
    let r:=rawCofactorPath G u
    evalNormalizedDeckPath G u 0 4=row0P4 a u (2:R) ((r 0).coeff 1) ((r 1).coeff 1) := by
  let r:=rawCofactorPath G u
  let v : R[X]:=X+C (2:R)
  have e0 : (r 0).coeff 0=0 := by
    change (rawCofactorPath G u 0).coeff 0=0
    rwa [raw_cofactor_path_constant,origin]
  have e1 : (r 1).coeff 0=0 := by
    change (rawCofactorPath G u 1).coeff 0=0
    rwa [raw_cofactor_path_constant,origin]
  have x0 : X*(r 0).divX=r 0 := by
    simpa only [e0,C_0,add_zero] using X_mul_divX_add (r 0)
  have x1 : X*(r 1).divX=r 1 := by
    simpa only [e1,C_0,add_zero] using X_mul_divX_add (r 1)
  have n : normalizedDeckPath G u 4=row0P4 G (C u) v (r 0).divX (r 1).divX := by
    rw [normalizedDeckPath,ite_eq_left (show markOrder (4:Fin 6)=1 by decide)]
    change divXPair (reducedClockDeck G (C u) v r 4)=_
    have h : reducedClockDeck G (C u) v r 4=
        archiveScalePair (X:R[X]) (row0P4 G (C u) v (r 0).divX (r 1).divX) := by
      calc
        _=row0P4 G (C u) v (r 0) (r 1):=four_raw G (C u) v r
        _=row0P4 G (C u) v (X*(r 0).divX) (X*(r 1).divX):=
          congrArg₂ (row0P4 G (C u) v) x0.symm x1.symm
        _=_:=scale_four G (C u) v X (r 0).divX (r 1).divX
    rw [h,divX_pair_multiply]
  let f:=evalRingHom (0:R)
  have ga : f G=a:=origin
  have cu : f (C u)=u:=eval_C
  have vv : f v=(2:R) := by
    change ((X:R[X])+C (2:R)).eval 0=2
    rw [Polynomial.eval_add,eval_X,eval_C,zero_add]
  have er (i : Fin 4) : f ((r i).divX)=(r i).coeff 1 := by
    change (r i).divX.eval 0=(r i).coeff 1
    rw [←coeff_zero_eq_eval_zero,coeff_divX]
  change archiveMapPair f (normalizedDeckPath G u 4)=_
  rw [n,map_four,ga,cu,vv,er 0,er 1]

private theorem exact_three_zero (G : R[X]) (a u : R) (origin : G.eval 0=a)
    (h0 : archiveRawNormalizedR a u (2:R) 0=0)
    (h2 : archiveRawNormalizedR a u (2:R) 2=0) :
    evalNormalizedDeckPath G u 0 3=⟨0,0⟩ := by
  unfold evalNormalizedDeckPath normalizedDeckPath
  rw [ite_eq_right (show markOrder (3:Fin 6)≠1 by decide),literal_deck_path_eval,origin,zero_add]
  let r:=archiveRawNormalizedR a u (2:R)
  change reducedMiddle a u (2:R) r true=⟨0,0⟩
  have z : reducedRearWedge a (2:R) r=(fun _ _=>0) := by
    funext i j
    simp only [reducedRearWedge,subKernel,scaleKernel,
      show r 0=0 from h0,show r 2=0 from h2,zero_mul,sub_zero]
  simp [reducedMiddle,reducedLeftRead,z,leftCross,ExteriorPencil.contract]

theorem actual_shared_zero_pair [IsDomain R] (a u w : R)
    (clean : u^2=1+2*u) (root : centerTwoCubic u a=0)
    (inverse : w*(rawGatePoly u (2:R)).derivative.eval a=1) :
    let p:=evalNormalizedDeckPath (rawGateSecondPath u a w) u 0
    p 3=⟨0,0⟩ ∨ p 4=⟨0,0⟩ := by
  let G:=rawGateSecondPath u a w
  let r:=rawCofactorPath G u
  let p:=evalNormalizedDeckPath G u 0
  let x:=(r 0).coeff 1
  let y:=(r 1).coeff 1
  let q2:=archiveRawNormalizedR a u (2:R) 2
  let q3:=archiveRawNormalizedR a u (2:R) 3
  let D (j : Fin 3):=columnEntry (sideColumn true a u) j
  let Cside (j : Fin 3):=columnEntry (sideColumn false a u) j
  have ga : G.eval 0=a:=raw_gate_second_path_constant u a w
  obtain ⟨h0,h1⟩:=exact_clean_raw_R01_zero_on_cubic u a clean root
  change p 3=⟨0,0⟩ ∨ p 4=⟨0,0⟩
  by_cases h2 : q2=0
  · exact Or.inl (exact_three_zero G a u ga h0 h2)
  · have tan : y*q2=x*q3:=center_two_gate_tangent u a w inverse h0 h1
    obtain ⟨side,allZero⟩:=side_cofactors_on_cubic a u clean root
    have live : ∃l,D l≠0 := by
      classical
      by_contra h
      apply h2
      apply allZero
      intro l
      by_contra ne
      exact h ⟨l,ne⟩
    obtain ⟨l,ne⟩:=live
    have eq : D l*y=Cside l*x := by
      apply mul_left_cancel₀ h2
      have e : D l*q3=Cside l*q2:=side l
      linear_combination D l*tan+x*e
    have nz : row0P4 a u (2:R) (D l) (Cside l)=⟨0,0⟩:=
      side_model_four_zero a u clean root l
    have compare : archiveScalePair (D l) (row0P4 a u (2:R) x y)=
        archiveScalePair x (row0P4 a u (2:R) (D l) (Cside l)) := by
      rw [←scale_four,←scale_four,eq,mul_comm (D l) x,mul_comm (Cside l) x]
    rw [nz] at compare
    right
    change evalNormalizedDeckPath G u 0 4=⟨0,0⟩
    rw [exact_four_read G a u ga h0 h1]
    change row0P4 a u (2:R) x y=⟨0,0⟩
    apply pair_eq
    · apply mul_left_cancel₀ ne
      simpa only [archiveScalePair,mul_zero] using congrArg Pair.x compare
    · apply mul_left_cancel₀ ne
      simpa only [archiveScalePair,mul_zero] using congrArg Pair.z compare

/-- All three ordinary words vanish at the exact formal center,
for every terminal sequence. No side arithmetic is an input. -/
theorem actual_center_ordinary_words_zero [IsDomain R] (a u w : R)
    (clean : u^2=1+2*u) (root : centerTwoCubic u a=0)
    (inverse : w*(rawGatePoly u (2:R)).derivative.eval a=1)
    (f : ℕ→R) (i : Fin 3) :
    let p:=evalNormalizedDeckPath (rawGateSecondPath u a w) u 0
    finishWord p i (readSuffix a p f)=0 := by
  let p:=evalNormalizedDeckPath (rawGateSecondPath u a w) u 0
  change finishWord p i (readSuffix a p f)=0
  rw [shared_suffix_of_zero_pair a p f (actual_shared_zero_pair a u w clean root inverse)]
  simp [finishWord,twoMarks]

/-- The three normalized row constants vanish; no higher coefficient,
pivot unit, or punctured exclusion is asserted. -/
theorem actual_center_all_ordinary_rows_zero [IsDomain R] (a u w d ε : R) (front : Fin 3→R)
    (clean : u^2=1+2*u) (root : centerTwoCubic u a=0)
    (inverse : w*(rawGatePoly u (2:R)).derivative.eval a=1) :
    factoredOrdinaryRow 2 0 a 2 front ε
      (evalNormalizedDeckPath (rawGateSecondPath u a w) u 0) d=(fun _ _=>0) := by
  let p:=evalNormalizedDeckPath (rawGateSecondPath u a w) u 0
  have z (i : Fin 3) (F : ℕ→R) : finishWord p i (readSuffix a p F)=0 :=
    actual_center_ordinary_words_zero a u w clean root inverse F i
  have n (i : Fin 3) : factoredNodal 2 0 a 2 p d i=⟨0,0,0⟩ := by
    simp only [factoredNodal,z,zero_mul,mul_zero,neg_zero,sub_zero]
  funext i j
  change factoredOrdinaryRow 2 0 a 2 front ε p d i j=0
  fin_cases j <;> simp [factoredOrdinaryRow,n,archiveCenterBE,archiveCenterZE,
    archiveDividedBE,archiveDividedZE]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2SideZero
