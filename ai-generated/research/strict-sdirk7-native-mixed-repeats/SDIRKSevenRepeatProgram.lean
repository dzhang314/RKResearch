module

public import SDIRKSevenConcreteMixedData

@[expose] public section

/-! # Shared physical selector tables and arithmetic circuit for five repeat hits -/
namespace RKResearch.Certified.MixedResidue

def bankIndices : List (Fin 6) := [0,1,2,3,4,5]

def testedHits : List (Fin 6) := [1,2,3,4,5]

def bankPairs : List (Fin 6×Fin 6) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]

/-- Indices 0,1,...,5 are the six fixed labels, with the last three
the true arithmetic rear slots in chronological order. -/
def repeatPair (hit : Fin 6) : Fin 6×Fin 6 :=
  if hit=3 then (4,5) else if hit=4 then (3,5) else (3,4)

def fixedSlot (j : Fin 6) : Fin 8 :=
  if j=0 then 0 else ⟨j.val+2,Nat.succ_lt_succ (Nat.succ_lt_succ j.isLt)⟩

def keepExcept (j : Fin 6) : List (Fin 6) := bankIndices.filter (fun i=>i != j)

def keepMask (j : Fin 6) : List (Fin 6) := bankIndices.filter (fun i=>(i != 0)&&(i != j))

section Program

variable {R : Type u} [Arithmetic R]

def fixedReads (z v a c : R) (i : Fin 6) : R :=
  match i.val with
  | 0 => numR 1
  | 1 => a
  | 2 => c
  | 3 => z ⊖ numR 1 ⊖ numR 2*v
  | 4 => z ⊖ numR 1 ⊖ v
  | _ => z ⊖ numR 1

def rProduct (p : List R) : R :=
  p.foldr (fun a b=>a*b) (numR 1)

def meanNodal (z : R) (nodes : List R) : R :=
  meanFrom z 0 (nodalCoeffs nodes)

def repeatSep (f : Fin 6→R) : R :=
  rProduct (bankPairs.map (fun q=>f q.1 ⊖ f q.2))

def repeatWk (z : R) (f : Fin 6→R) : R :=
  meanNodal z (bankIndices.map f)

def repeatCardinal (z : R) (f : Fin 6→R) (k : R) (j : Fin 6) : R :=
  meanNodal z (k::(keepExcept j).map f)

def repeatComp (f : Fin 6→R) (hit : Fin 6) : R := numR 4 ⊖ f hit

def repeatKap (f : Fin 6→R) (hit : Fin 6) : R := f hit*repeatComp f hit ⊖ numR 2

def repeatU (z : R) (f : Fin 6→R) (hit i : Fin 6) : R :=
  let k := repeatComp f hit
  (k ⊖ f i)*repeatCardinal z f k 0+(f i ⊖ numR 1)*repeatKap f hit*repeatWk z f

def repeatV (z v : R) (f : Fin 6→R) (hit i : Fin 6) : R :=
  seedAt (samples v) (z ⊖ f i)*repeatCardinal z f (repeatComp f hit) i

def repeatDet (z v : R) (f : Fin 6→R) (hit : Fin 6) : R :=
  let p := repeatPair hit
  repeatU z f hit p.1*repeatV z v f hit p.2 ⊖ repeatU z f hit p.2*repeatV z v f hit p.1

def repeatCore (z v : R) (f : Fin 6→R) : List R :=
  repeatSep f :: testedHits.map (repeatDet z v f)

def repeatGateProgram (z : R) : List R :=
  let v := spacing z
  let T := divR (bihorner z v centerTCoeffs) (numR 720)
  let L := divR (bihorner z v centerLCoeffs) (numR 5040)
  let M := divR (bihorner z v centerMCoeffs) (numR 5040)
  T :: repeatCore z v (fixedReads z v (divR (z*L) T) (divR (z*M) T))

end Program
end RKResearch.Certified.MixedResidue
end
