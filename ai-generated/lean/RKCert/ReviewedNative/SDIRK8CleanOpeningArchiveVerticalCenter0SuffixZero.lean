module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0DeckTransport
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0PathTangent
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0RightPair
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ActualSuffixZero
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ActualSuffixZero
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! The exact formal suffix vanishes at the lifted center-zero cubic.
The zero-R₂ branch uses pair 3. In the other branch, signed Laplace
and the gate tangent annul the two e23 polars of pair 4, with no
selected column pivot. No residue unit or next derivative is proved. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Deck
open Polynomial SmallProjectiveCubicCut ArchiveQ0
open ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ReducedDeck
open VerticalCenter0Model VerticalCenter0Sparse VerticalCenter0Right
open VerticalCenter2Model (rawGatePoly)
open VerticalCenter2Deck VerticalCenter2Suffix VerticalCenter2Row0 VerticalCenter2SideZero
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns (scale add)
open _root_.RKResearch.Certified.PolynomialFourColumnGuard

variable {R : Type*} [CommRing R]

private theorem zero_exact_four_read (G : R[X]) (a u : R) (origin : G.eval 0=a)
    (h0 : archiveRawNormalizedR a u (0:R) 0=0)
    (h1 : archiveRawNormalizedR a u (0:R) 1=0) :
    let r:=rawZeroCofactorPath G u
    evalNormalizedZeroDeckPath G u 0 4=row0P4 a u (0:R) ((r 0).coeff 1) ((r 1).coeff 1) := by
  let r:=rawZeroCofactorPath G u
  have e0 : (r 0).coeff 0=0 := by
    change (rawZeroCofactorPath G u 0).coeff 0=0
    rwa [raw_zero_cofactor_path_constant,origin]
  have e1 : (r 1).coeff 0=0 := by
    change (rawZeroCofactorPath G u 1).coeff 0=0
    rwa [raw_zero_cofactor_path_constant,origin]
  have x0 : X*(r 0).divX=r 0 := by
    simpa only [e0,C_0,add_zero] using X_mul_divX_add (r 0)
  have x1 : X*(r 1).divX=r 1 := by
    simpa only [e1,C_0,add_zero] using X_mul_divX_add (r 1)
  have n : normalizedZeroDeckPath G u 4=row0P4 G (C u) (X:R[X]) (r 0).divX (r 1).divX := by
    rw [normalizedZeroDeckPath,ite_eq_left (show markOrder (4:Fin 6)=1 by decide)]
    change divXPair (reducedClockDeck G (C u) (X:R[X]) r 4)=_
    have h : reducedClockDeck G (C u) (X:R[X]) r 4=
        archiveScalePair (X:R[X]) (row0P4 G (C u) X (r 0).divX (r 1).divX) := by
      calc
        _=row0P4 G (C u) X (r 0) (r 1):=four_raw G (C u) X r
        _=row0P4 G (C u) X (X*(r 0).divX) (X*(r 1).divX):=
          congrArg₂ (row0P4 G (C u) X) x0.symm x1.symm
        _=_:=scale_four G (C u) X X (r 0).divX (r 1).divX
    rw [h,divX_pair_multiply]
  let f:=evalRingHom (0:R)
  have ga : f G=a:=origin
  have cu : f (C u)=u:=eval_C
  have vv : f (X:R[X])=0:=eval_X
  have er (i : Fin 4) : f ((r i).divX)=(r i).coeff 1 := by
    change (r i).divX.eval 0=(r i).coeff 1
    rw [←coeff_zero_eq_eval_zero,coeff_divX]
  change archiveMapPair f (normalizedZeroDeckPath G u 4)=_
  rw [n,map_four,ga,cu,vv,er 0,er 1]

private theorem zero_exact_three_zero (G : R[X]) (a u : R) (origin : G.eval 0=a)
    (h0 : archiveRawNormalizedR a u (0:R) 0=0)
    (h2 : archiveRawNormalizedR a u (0:R) 2=0) :
    evalNormalizedZeroDeckPath G u 0 3=⟨0,0⟩ := by
  unfold evalNormalizedZeroDeckPath normalizedZeroDeckPath
  rw [ite_eq_right (show markOrder (3:Fin 6)≠1 by decide),literal_zero_deck_path_eval,origin]
  let r:=archiveRawNormalizedR a u (0:R)
  change reducedMiddle a u (0:R) r true=⟨0,0⟩
  have z : reducedRearWedge a (0:R) r=(fun _ _=>0) := by
    funext i j
    simp only [reducedRearWedge,subKernel,scaleKernel,
      show r 0=0 from h0,show r 2=0 from h2,zero_mul,sub_zero]
  simp [reducedMiddle,reducedLeftRead,z,leftCross,ExteriorPencil.contract]

private theorem zero_laplace_ab (P : Fin 4→Segre.Col R)
    (h0 : cofactors P 0=0) (h1 : cofactors P 1=0) :
    cofactors P 2*(P 2).a+cofactors P 3*(P 3).a=0 ∧
      cofactors P 2*(P 2).b+cofactors P 3*(P 3).b=0 := by
  have ab (read : Segre.Col R→R)
      (caseRead : read=Segre.Col.a ∨ read=Segre.Col.b) :
      cofactors P 0*read (P 0)+cofactors P 1*read (P 1)+
        (cofactors P 2*read (P 2)+cofactors P 3*read (P 3))=0 := by
    rcases caseRead with h|h
    · rw [h]
      simp [cofactors,Segre.det]
      ring
    · rw [h]
      simp [cofactors,Segre.det]
      ring
  constructor
  · simpa only [h0,h1,zero_mul,add_zero,zero_add] using ab Segre.Col.a (Or.inl rfl)
  · simpa only [h0,h1,zero_mul,add_zero,zero_add] using ab Segre.Col.b (Or.inr rfl)

theorem actual_center_zero_shared_pair [IsDomain R] [CharZero R] (a u w : R)
    (clean : u^2=1+2*u) (root : centerZeroCubic u a=0)
    (inverse : w*(rawGatePoly u (0:R)).derivative.eval a=1) :
    let p:=evalNormalizedZeroDeckPath (rawGateZeroSecondPath u a w) u 0
    p 3=⟨0,0⟩ ∨ p 4=⟨0,0⟩ := by
  let G:=rawGateZeroSecondPath u a w
  let r:=rawZeroCofactorPath G u
  let p:=evalNormalizedZeroDeckPath G u 0
  let x:=(r 0).coeff 1
  let y:=(r 1).coeff 1
  let q:=archiveRawNormalizedR a u (0:R)
  let B:=normalized a u (0:R)
  have ga : G.eval 0=a:=raw_gate_zero_second_path_constant u a w
  obtain ⟨h0,h1⟩:=exact_clean_center_zero_raw_R01_zero_on_cubic a u clean root
  change p 3=⟨0,0⟩ ∨ p 4=⟨0,0⟩
  by_cases h2 : q 2=0
  · exact Or.inl (zero_exact_three_zero G a u ga h0 h2)
  · have tan : y*q 2=x*q 3:=center_zero_gate_tangent u a w inverse h0 h1
    have la : q 2*(B 2).a+q 3*(B 3).a=0 := (zero_laplace_ab B h0 h1).1
    have lb : q 2*(B 2).b+q 3*(B 3).b=0 := (zero_laplace_ab B h0 h1).2
    have xa : x*(B 2).a+y*(B 3).a=0 := by
      apply mul_left_cancel₀ h2
      linear_combination x*la+(B 3).a*tan
    have xb : x*(B 2).b+y*(B 3).b=0 := by
      apply mul_left_cancel₀ h2
      linear_combination x*lb+(B 3).b*tan
    let k:=reducedFrontWedge a u ![x,y,0,0]
    let A:=Y a k e23
    have e : A=subColumn (scale x (zeroSideColumn false a u)) (scale y (zeroSideColumn true a u)) := by
      change Y a (subKernel (scaleKernel x (J a u)) (scaleKernel y (W a u))) e23=_
      rw [Y_sub_left,Y_scale_left,Y_scale_left]
      rfl
    have sc : scale (16:R) A=add (scale x (B 2)) (scale y (B 3)) := by
      rw [e]
      change _=add (scale x (normalized a u (0:R) 2)) (scale y (normalized a u (0:R) 3))
      rw [normalized_two_zero_scale,normalized_three_zero_scale]
      simp only [scale,subColumn,add]
      congr 1 <;> ring
    have n16 : (16:R)≠0 := by
      have h : ((16:ℕ):R)≠0 := Nat.cast_ne_zero.mpr (by decide)
      simpa only [Nat.cast_ofNat] using h
    have az : A.a=0 := by
      have az' : (16:R)*A.a=(16:R)*0 := by
        simpa only [scale,add,xa,mul_zero] using congrArg (fun z : Segre.Col R=>z.a) sc
      exact mul_left_cancel₀ n16 az'
    have bz : A.b=0 := by
      have bz' : (16:R)*A.b=(16:R)*0 := by
        simpa only [scale,add,xb,mul_zero] using congrArg (fun z : Segre.Col R=>z.b) sc
      exact mul_left_cancel₀ n16 bz'
    right
    change evalNormalizedZeroDeckPath G u 0 4=⟨0,0⟩
    rw [zero_exact_four_read G a u ga h0 h1]
    change row0P4 a u (0:R) x y=⟨0,0⟩
    have read : row0P4 a u (0:R) x y=
        ⟨(1-5*a)*(-(16:R)*A.a)+16*a^2*A.b,-(16:R)*A.a⟩ :=
      center_zero_fourth_pair_read a u x y
    rw [read,az,bz]
    simp only [mul_zero,add_zero]

theorem actual_center_zero_ordinary_words_zero [IsDomain R] [CharZero R] (a u w : R)
    (clean : u^2=1+2*u) (root : centerZeroCubic u a=0)
    (inverse : w*(rawGatePoly u (0:R)).derivative.eval a=1)
    (f : ℕ→R) (i : Fin 3) :
    let p:=evalNormalizedZeroDeckPath (rawGateZeroSecondPath u a w) u 0
    finishWord p i (readSuffix a p f)=0 := by
  let p:=evalNormalizedZeroDeckPath (rawGateZeroSecondPath u a w) u 0
  change finishWord p i (readSuffix a p f)=0
  rw [shared_suffix_of_zero_pair a p f (actual_center_zero_shared_pair a u w clean root inverse)]
  simp [finishWord,twoMarks]

theorem actual_center_zero_all_ordinary_rows_zero [IsDomain R] [CharZero R]
    (a u w d ε : R) (front : Fin 3→R)
    (clean : u^2=1+2*u) (root : centerZeroCubic u a=0)
    (inverse : w*(rawGatePoly u (0:R)).derivative.eval a=1) :
    factoredOrdinaryRow 0 0 a 0 front ε
      (evalNormalizedZeroDeckPath (rawGateZeroSecondPath u a w) u 0) d=(fun _ _=>0) := by
  let p:=evalNormalizedZeroDeckPath (rawGateZeroSecondPath u a w) u 0
  have z (i : Fin 3) (F : ℕ→R) : finishWord p i (readSuffix a p F)=0 :=
    actual_center_zero_ordinary_words_zero a u w clean root inverse F i
  have n (i : Fin 3) : factoredNodal 0 0 a 0 p d i=⟨0,0,0⟩ := by
    simp only [factoredNodal,z,zero_mul,mul_zero,neg_zero,sub_zero]
  funext i j
  change factoredOrdinaryRow 0 0 a 0 front ε p d i j=0
  fin_cases j <;> simp [factoredOrdinaryRow,n,archiveCenterBE,archiveCenterZE,
    archiveDividedBE,archiveDividedZE]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Deck
