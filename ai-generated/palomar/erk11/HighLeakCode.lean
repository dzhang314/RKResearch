module

public import LowTailCode
public import LeakPolynomialCode

@[expose] public section

namespace ERKPhysical.ClockMesh
open Cards Leak FinalQuadratic
set_option maxRecDepth 150000
set_option maxHeartbeats 0

def basicLow : Array (Array (Int×Nat)) :=
 #[#[],#[(2,3)],#[(1,4),(3,4)],#[(1,1),(-3,1),(4,1)],#[(-1,1),(6,1),(-4,1),(1,1)]]

def lowPhysical (i j : Nat) : Ref :=
  if i<5 then let q := (basicLow[i]!)[j]!
    arRef.mul (some scaleAddr) (arRef.lit q.1 q.2)
  else if i=5 then arRef.mul (some scaleAddr) (baseSix arRef (some wAddr))[j]!
  else literalOldSeven j

theorem allLowTaps :
    (List.range 7).all (fun i=>
      (List.range i).all (fun j=>decide (lowPhysical i j=some (idsA[i]!)[j]!)))=true := by decide +kernel

def Lstar {R : Type} (o : Arithmetic R) (w : R) : List R :=
  [o.lit 0 1,o.lit 0 1,o.mul (o.lit 5 4) w,
   o.mul (o.lit (-5) 12) (o.add (o.mul (o.lit 3 1) w) (o.lit 2 1)),
   o.mul (o.lit 5 16) (o.add w (o.lit 3 1)),o.lit (-1) 4]

def derivRef {R : Type} (o : Arithmetic R) (p : List R) : List R :=
  (p.tail.zipIdx 1).map fun (a,i)=>o.mul (o.lit i 1) a

def Lids : List Nat := [1304,1304,18,23,26,28]
def dLids : List Nat := [1304,2166,2167,2169,2171]
def Lreads : Array Nat := #[234,2221,2234,2249,2266,2285,2285]
def dLreads : Array Nat := #[2178,2185,2192,2199,2206,2213,2213]
def Greads : Array Nat := #[224,2127,2137,2147,2157,2158,2160]

def oldAt (i : Nat) : Ref := some Lreads[i]!
def oldPrimeAt (i : Nat) : Ref := some dLreads[i]!
def physicalHeadG (i : Nat) : Ref := some Greads[i]!

def evaluatedG (i : Nat) : Ref :=
  let b := ev arRef (some XIds[i]!) (gIds.map some)
  if i=5 then arRef.add b (some 6)
  else if i=6 then subR arRef b (some 6)
  else b

theorem leakCoefficientCode :
    Lstar arRef (some wAddr)=Lids.map some ∧
    derivRef arRef (Lids.map some)=dLids.map some := by decide +kernel

theorem leakageReadCode :
    (List.range 7).all (fun i=>decide
      (ev arRef (some ratioIds[i]!) (Lids.map some)=oldAt i))=true := by decide +kernel

theorem leakageDerivCode :
    (List.range 7).all (fun i=>decide
      (ev arRef (some ratioIds[i]!) (dLids.map some)=oldPrimeAt i))=true := by decide +kernel

theorem physicalGReadCode :
    (List.range 7).all (fun i=>decide (evaluatedG i=physicalHeadG i))=true := by decide +kernel

def firstHighTap (i : Nat) : Ref :=
  divR arRef
    (subR arRef (arRef.mul (some scaleAddr) (subR arRef (oldAt i) (physicalHeadG i)))
      (accum arRef (some zeroAddr) ((List.range (i-1)).map fun j=>
        arRef.mul (some (idsA[i+7]!)[j+8]!) (oldPrimeAt (j+1)))))
    (oldPrimeAt 0)

theorem firstHighAddress :
    subR arRef (physicalHeadG 0) (oldAt 0)=some (ERKShort.shortOut[0]!) := by decide +kernel

theorem allDrivenTaps :
    (List.range 6).all (fun i=>decide (firstHighTap (i+1)=some (idsA[i+8]!)[7]!))=true := by decide +kernel

def unscaledIDs : List Nat := [85,83,81,79,77,75]

theorem normalizationOperands :
    (synthetic arRef (some 3) (mix arRef (some 3)).tail).2=unscaledIDs.map some ∧
    ev arRef (some oneThirdAddr) (unscaledIDs.map some)=some 103 ∧
    ev arRef (some wAddr) (Lids.map some)=some 93 := by decide +kernel

theorem scaleNormalization :
    divR arRef (some 93) (some 103)=some leakScale ∧
    noZero 103=true ∧ noZero 2178=true := by decide +kernel

#print axioms leakCoefficientCode
#print axioms leakageReadCode
#print axioms leakageDerivCode
#print axioms physicalGReadCode
#print axioms normalizationOperands
#print axioms allLowTaps
#print axioms firstHighAddress
#print axioms allDrivenTaps
#print axioms scaleNormalization
end ERKPhysical.ClockMesh
