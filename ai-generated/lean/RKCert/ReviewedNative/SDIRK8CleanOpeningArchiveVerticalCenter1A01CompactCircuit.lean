module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1A01PairProjection
public import RKCert.ReviewedNative.IntegerKroneckerCircuit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Short two-variable circuits for the six A01 columns.
All right-site reads are decomposable pairs, never dense exterior
convolutions. This file interprets the literal circuit but does
not reduce a single numerical coefficient. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open SmallProjectiveCubicCut GradedPathHeight.MiddlePencil IntegralWord
open ArchiveQ0 ArchiveQ0.FrontSlot ArchiveQ0.ExteriorPencil
open ArchiveQ0.ExteriorPencil.NormalizedColumns
open VerticalCenter1Sparse (e12 oneE02)
open IntegerPolyRootReplay
open IntegerPolyRootReplay.Kronecker (Circuit value)

local infixl:65 " ⊞ " => Circuit.add
local infixl:65 " ⊟ " => Circuit.sub
local infixl:70 " ⊠ " => Circuit.mul

def a01Int (i : ℤ) : Circuit := .atom [i]
def a01Gd : Circuit := .atom [0,1]
def a01Gd2 : Circuit := .atom [0,0,1]
def a01Ngd3 : Circuit := .atom [0,0,0,-1]

def a01Base : Fin 4→Circuit :=
  ![a01Ngd3,.atom [0,0,3],.atom [0,-3],a01Int 1]

def a01Clock : Fin 4→Circuit :=
  let z : Circuit:=.y
  ![a01Gd2 ⊠ (z ⊟ a01Int 1),a01Gd ⊠ (a01Int 3 ⊟ a01Int 2 ⊠ z),
    z ⊟ a01Int 2,a01Int 0]

def a01Head : Fin 4→Circuit :=
  let z : Circuit:=.y
  ![a01Int 2 ⊠ a01Gd2 ⊠ z ⊠ z ⊠ (z ⊟ a01Int 1),
    a01Int (-2) ⊠ a01Gd ⊠ z ⊠ (a01Int 2 ⊠ z ⊟ a01Int 1) ⊠ (z ⊟ a01Int 2),
    a01Int 2 ⊠ (z ⊟ a01Int 1) ⊠ (z ⊟ a01Int 1) ⊠ (z ⊟ a01Int 2),a01Int 0]

def a01Hop : Fin 4→Circuit :=
  ![a01Int (-1) ⊠ a01Gd ⊠ a01Head 0,a01Head 0 ⊟ a01Gd ⊠ a01Head 1,
    a01Head 1 ⊟ a01Gd ⊠ a01Head 2,a01Head 2]

def a01Front (front j : Bool) : Fin 4→Circuit :=
  if front then (if j then a01Head else a01Hop) else (if j then a01Clock else a01Base)

def a01Word (w : Fin 3) (i j : Fin 4) : Circuit :=
  let A:=(mass (i.val+j.val+1):ℤ)
  let B:=(mass (i.val+j.val+2):ℤ)
  ![a01Int A,.atom [B,-A],a01Int (Int.ofNat ((i.val+1)*mass (i.val+j.val+2)))] w

def a01Mom (front : Bool) (w : Fin 3) (p : Bool) (j : Fin 4) : Circuit :=
  a01Front front p 0 ⊠ a01Word w 0 j ⊞ a01Front front p 1 ⊠ a01Word w 1 j ⊞
    a01Front front p 2 ⊠ a01Word w 2 j ⊞ a01Front front p 3 ⊠ a01Word w 3 j

/-- Rear slot 0 uses the fixed J pair, slot 1 the e12 pair,
and slot 2 the e02 pair. Only the necessary front moments occur. -/
def a01Table (front : Bool) (rear w : Fin 3) : Two Circuit :=
  fun i j=>
    let h:=a01Mom front w j
    ![(if i then a01Gd ⊠ h 1 ⊟ h 2 else a01Ngd3 ⊠ h 0 ⊞ h 3),
      h (if i then 2 else 1),h (if i then 2 else 0)] rear

def a01DetC (t : Two Circuit) : Circuit :=
  t false false ⊠ t true true ⊟ t false true ⊠ t true false

def a01PolarC (m t : Two Circuit) : Circuit :=
  m false false ⊠ t true true ⊞ t false false ⊠ m true true ⊟
    m false true ⊠ t true false ⊟ t false true ⊠ m true false

def a01PairCol (front : Bool) (rear : Fin 3) : Segre.Col Circuit :=
  let m:=a01Table front rear 0
  let t:=a01Table front rear 1
  let n:=a01Table front rear 2
  ⟨a01DetC t,a01PolarC m t,a01PolarC n t⟩

def a01_weight (front : Bool) (rear : Fin 3) : ℤ :=
  if rear=0 then (if front then -4 else 16) else (if front then 1 else 4)

/-- C0,C1 at slot zero then the two bare e12 and e02 columns.
The sign of the opening W,J column is included here. -/
def a01PhysColumn (front : Bool) (rear : Fin 3) : Segre.Col Circuit :=
  let c:=a01PairCol front rear
  let s:=a01Int (a01_weight front rear)
  ⟨s ⊠ c.a,s ⊠ c.b,s ⊠ c.c⟩

variable {R : Type*} [CommRing R]

def a01FrontPair (g u : R) (front : Bool) : Bool→Vectors R :=
  if front then a01PairVectors (rearHop g u) (rearHead g u)
    else a01PairVectors (baseHop g) (reducedClock g u)

def a01RearPair (g : R) (r : Fin 3) : Bool→Vectors R :=
  ![a01J1Pair g,a01E12Pair,a01E02Pair] r

def a01Words (w : Fin 3) : List (Option R) :=
  ![[],[none],[some 0]] w

private theorem a01_val_front (g u : R) (s b : Bool) (i : Fin 4) :
    value g u (a01Front s b i)=a01FrontPair g u s b i := by
  cases s <;> cases b <;> fin_cases i <;>
    simp [a01Front,a01FrontPair,a01PairVectors,a01Base,a01Clock,a01Hop,a01Head,
      a01Int,a01Gd,a01Gd2,a01Ngd3,value,IntegerPolyRootReplay.eval,baseHop,reducedClock,
      rearHop,rearHead,a0,a1,a2] <;> ring

private theorem a01_val_word (g u : R) (w : Fin 3) (i j : Fin 4) :
    value g u (a01Word w i j)=wordBasis g (a01Words w) i j := by
  have h : i.val+1+j.val+1=i.val+j.val+2 := by omega
  fin_cases w <;> simp [a01Word,a01Words,a01Int,value,IntegerPolyRootReplay.eval,wordBasis,
    readTerminal,basisMoment,affine,h,Nat.cast_mul,Nat.cast_add] <;> ring

private theorem a01_val_mom (g u : R) (s : Bool) (w : Fin 3) (p : Bool) (j : Fin 4) :
    value g u (a01Mom s w p j)=a01FrontMoment g (a01Words w) (a01FrontPair g u s p) j := by
  simp only [a01Mom,value,a01_val_front,a01_val_word,a01FrontMoment,dotFour]

private theorem a01_val_table (g u : R) (s : Bool) (r w : Fin 3) (i j : Bool) :
    value g u (a01Table s r w i j)=a01PairTable g (a01Words w) (a01FrontPair g u s) (a01RearPair g r) i j := by
  fin_cases r
  · change value g u (if i then a01Gd ⊠ a01Mom s w j 1 ⊟ a01Mom s w j 2
        else a01Ngd3 ⊠ a01Mom s w j 0 ⊞ a01Mom s w j 3)=
        a01PairTable g (a01Words w) (a01FrontPair g u s) (a01J1Pair g) i j
    rw [a01_pair_table_J1]
    cases i <;> simp [value,a01Gd,a01Ngd3,IntegerPolyRootReplay.eval,a01_val_mom] <;> ring
  · change value g u (a01Mom s w j (if i then 2 else 1))=
        a01PairTable g (a01Words w) (a01FrontPair g u s) a01E12Pair i j
    rw [a01_pair_table_e12,a01_val_mom]
  · change value g u (a01Mom s w j (if i then 2 else 0))=
        a01PairTable g (a01Words w) (a01FrontPair g u s) a01E02Pair i j
    rw [a01_pair_table_e02,a01_val_mom]

def a01ReadColumn (g u : R) (p : Segre.Col Circuit) : Segre.Col R :=
  ⟨value g u p.a,value g u p.b,value g u p.c⟩

private theorem a01_val_pair_col (g u : R) (s : Bool) (r : Fin 3) :
    a01ReadColumn g u (a01PairCol s r)=a01PairProjection g (a01FrontPair g u s) (a01RearPair g r) := by
  simp only [a01ReadColumn,a01PairCol,a01DetC,a01PolarC,value,a01_val_table,
    a01PairProjection,a01Triple,detTwo,polar] <;> congr 1 <;> ring

private theorem a01_val_phys_col (g u : R) (s : Bool) (r : Fin 3) :
    a01ReadColumn g u (a01PhysColumn s r)=
      _root_.RKResearch.Certified.PolynomialRankOneConstantColumns.scale ((a01_weight s r:ℤ):R) (a01PairProjection g (a01FrontPair g u s) (a01RearPair g r)) := by
  rw [←a01_val_pair_col g u s r]
  simp only [a01ReadColumn,a01PhysColumn,a01Int,value,IntegerPolyRootReplay.eval,mul_zero,add_zero,_root_.RKResearch.Certified.PolynomialRankOneConstantColumns.scale]

private theorem a01_cast_weight (s : Bool) (r : Fin 3) :
    ((a01_weight s r:ℤ):R)=
      (if r=0 then (if s then -(4:R) else 16) else (if s then 1 else 4)) := by
  cases s <;> fin_cases r <;> norm_num [a01_weight]

theorem a01_circuit_opening_zero (g u : R) :
    a01ReadColumn g u (a01PhysColumn false 0)=normalized g u (1:R) 0 := by
  rw [a01_val_phys_col,a01_cast_weight]
  change _root_.RKResearch.Certified.PolynomialRankOneConstantColumns.scale (16:R) (a01PairProjection g (a01PairVectors (baseHop g) (reducedClock g u))
    (a01J1Pair g))=Y g (scaleKernel 4 (view (baseHop g) (reducedClock g u))) (J g (1:R))
  have read:=a01_pair_centered_J g (a01PairVectors (baseHop g) (reducedClock g u))
  change Y g (view (baseHop g) (reducedClock g u)) (J g (1:R))=
    _root_.RKResearch.Certified.PolynomialRankOneConstantColumns.scale (4:R) (a01PairProjection g (a01PairVectors (baseHop g) (reducedClock g u)) (a01J1Pair g)) at read
  rw [Y_scale_left,read]
  simp only [_root_.RKResearch.Certified.PolynomialRankOneConstantColumns.scale]
  congr 1 <;> ring

theorem a01_circuit_opening_one (g u : R) :
    a01ReadColumn g u (a01PhysColumn true 0)=normalized g u (1:R) 1 := by
  rw [a01_val_phys_col,a01_cast_weight]
  change _root_.RKResearch.Certified.PolynomialRankOneConstantColumns.scale (-(4:R)) (a01PairProjection g (a01PairVectors (rearHop g u) (rearHead g u))
    (a01J1Pair g))=_root_.RKResearch.Certified.PolynomialRankOneConstantColumns.scale (-1:R) (Y g (view (rearHop g u) (rearHead g u)) (J g (1:R)))
  have read:=a01_pair_centered_J g (a01PairVectors (rearHop g u) (rearHead g u))
  change Y g (view (rearHop g u) (rearHead g u)) (J g (1:R))=
    _root_.RKResearch.Certified.PolynomialRankOneConstantColumns.scale (4:R) (a01PairProjection g (a01PairVectors (rearHop g u) (rearHead g u)) (a01J1Pair g)) at read
  rw [read]
  simp only [_root_.RKResearch.Certified.PolynomialRankOneConstantColumns.scale]
  congr 1 <;> ring

theorem a01_circuit_J_e12 (g u : R) :
    a01ReadColumn g u (a01PhysColumn false 1)=Y g (J g u) e12 := by
  rw [a01_val_phys_col,a01_cast_weight]
  exact (a01_pair_J_e12 g u).symm

theorem a01_circuit_W_e12 (g u : R) :
    a01ReadColumn g u (a01PhysColumn true 1)=Y g (W g u) e12 := by
  rw [a01_val_phys_col,a01_cast_weight]
  change _root_.RKResearch.Certified.PolynomialRankOneConstantColumns.scale (1:R) (a01PairProjection g (a01PairVectors (rearHop g u) (rearHead g u)) a01E12Pair)=_
  rw [a01_pair_W_e12]
  simp only [_root_.RKResearch.Certified.PolynomialRankOneConstantColumns.scale,one_mul]

theorem a01_circuit_J_e02 (g u : R) :
    a01ReadColumn g u (a01PhysColumn false 2)=Y g (J g u) oneE02 := by
  rw [a01_val_phys_col,a01_cast_weight]
  exact (a01_pair_J_e02 g u).symm

theorem a01_circuit_W_e02 (g u : R) :
    a01ReadColumn g u (a01PhysColumn true 2)=Y g (W g u) oneE02 := by
  rw [a01_val_phys_col,a01_cast_weight]
  change _root_.RKResearch.Certified.PolynomialRankOneConstantColumns.scale (1:R) (a01PairProjection g (a01PairVectors (rearHop g u) (rearHead g u)) a01E02Pair)=_
  rw [a01_pair_W_e02]
  simp only [_root_.RKResearch.Certified.PolynomialRankOneConstantColumns.scale,one_mul]

def a01Det3Circuit (x y z : Segre.Col Circuit) : Circuit :=
  x.a ⊠ (y.b ⊠ z.c ⊟ y.c ⊠ z.b) ⊟ y.a ⊠ (x.b ⊠ z.c ⊟ x.c ⊠ z.b) ⊞
    z.a ⊠ (x.b ⊠ y.c ⊟ x.c ⊠ y.b)

theorem a01_det3_circuit_read (g u : R) (x y z : Segre.Col Circuit) :
    value g u (a01Det3Circuit x y z)=
      Segre.det (a01ReadColumn g u x) (a01ReadColumn g u y) (a01ReadColumn g u z) := rfl

def a01PhysCircuit : Circuit :=
  let p:=a01PhysColumn false 0
  let q:=a01PhysColumn true 0
  let A:=a01PhysColumn false 1
  let B:=a01PhysColumn true 1
  let L:=a01PhysColumn false 2
  let M:=a01PhysColumn true 2
  let pol t:=a01Det3Circuit t L B ⊞ a01Det3Circuit t A M
  .atom [0,64] ⊠ (a01Det3Circuit p q A ⊠ pol q ⊞ a01Det3Circuit p q B ⊠ pol p)

theorem a01_phys_circuit_read (g u : R) :
    value g u a01PhysCircuit=(64:R)*g*centerOneA01Stencil g u := by
  simp only [a01PhysCircuit,value,a01_det3_circuit_read,a01_circuit_opening_zero,
    a01_circuit_opening_one,a01_circuit_J_e12,a01_circuit_W_e12,a01_circuit_J_e02,
    a01_circuit_W_e02,centerOneA01Stencil,centerOneA01Polar,IntegerPolyRootReplay.eval,
    Int.cast_zero,Int.cast_ofNat,mul_zero,add_zero] <;> ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
