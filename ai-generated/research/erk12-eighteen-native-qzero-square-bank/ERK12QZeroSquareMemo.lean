module
public import ERK12QZeroSquareArithmetic

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.QZeroSquare

/-- The only cached layer is the small Cramer bank. Every scalar in
that bank is compared against the exact interval arithmetic before
the bank can check either determinant. -/
def basisCount (early : Bool) : Nat := if early then 3 else 2

def exactBoxPivot (early : Bool) (a b : Nat) : Interval :=
  pivotDet Interval.ops early (constantRow Interval.ops early (fineBox a) (fineBox b))

def exactBoxBasis (early : Bool) (a b : Nat) : Nat → Nat → Interval :=
  scaledBasis Interval.ops early (constantRow Interval.ops early (fineBox a) (fineBox b))
    (exactBoxPivot early a b)

def encodeBasis (s : Nat) (K : Nat → Nat → Interval) : List (List Interval) :=
  (List.range s).map (fun i=>(List.range 5).map (fun j=>K i j))

def checkedLookup (s : Nat) (K : Nat → Nat → Interval) (T : List (List Interval))
    (i j : Nat) : Interval :=
  if i < s ∧ j < 5 then (T[i]?.getD [])[j]?.getD (Interval.ofInt 0) else K i j

theorem checked_lookup_exact {s : Nat} {K : Nat → Nat → Interval} {T : List (List Interval)}
    (same : encodeBasis s K=T) :
    checkedLookup s K T=K := by
  funext i j
  unfold checkedLookup
  split
  next h =>
    rw [←same]
    simp [encodeBasis,List.getElem?_range h.1,List.getElem?_range h.2]
  next h => rfl

def memoCheck (early : Bool) (a b : Nat) (T : List (List Interval)) : Bool :=
  let p := exactBoxPivot early a b
  let B := checkedLookup (basisCount early) (exactBoxBasis early a b) T
  p.away && (det4 Interval.ops (sampleSquare Interval.ops early fineBox a B)).away

/-- A literal Cramer cache, checked by exact equality, proves the
unmodified finite theorem. Nonzero checks never trust the cache alone. -/
theorem checkPair_of_memo (early : Bool) (a b : Nat) (T : List (List Interval))
    (correct : encodeBasis (basisCount early) (exactBoxBasis early a b)=T)
    (check : memoCheck early a b T=true) :
    checkPair early a b=true := by
  unfold memoCheck at check
  rw [checked_lookup_exact correct] at check
  exact check

/-- The expensive 4 × 4 sample bank is checked cell by cell in
the same exact interval algebra before using its determinant. -/
def encodeSquare (F : Nat → Nat → Interval) : List (List Interval) :=
  (List.range 4).map (fun i=>(List.range 4).map (fun j=>F i j))

def checkedSquareLookup (F : Nat → Nat → Interval) (T : List (List Interval))
    (i j : Nat) : Interval :=
  if i < 4 ∧ j < 4 then (T[i]?.getD [])[j]?.getD (Interval.ofInt 0) else F i j

theorem checked_square_lookup_exact {F : Nat → Nat → Interval} {T : List (List Interval)}
    (same : encodeSquare F=T) :
    checkedSquareLookup F T=F := by
  funext i j
  unfold checkedSquareLookup
  split
  next h =>
    rw [←same]
    simp [encodeSquare,List.getElem?_range h.1,List.getElem?_range h.2]
  next h => rfl

def exactBoxSamples (early : Bool) (a b : Nat) (T : List (List Interval)) : Nat → Nat → Interval :=
  sampleSquare Interval.ops early fineBox a
    (checkedLookup (basisCount early) (exactBoxBasis early a b) T)

def memoCheckSquare (early : Bool) (a b : Nat) (T U : List (List Interval)) : Bool :=
  (exactBoxPivot early a b).away &&
    (det4 Interval.ops (checkedSquareLookup (exactBoxSamples early a b T) U)).away

theorem checkPair_of_two_memos (early : Bool) (a b : Nat) (T U : List (List Interval))
    (basis : encodeBasis (basisCount early) (exactBoxBasis early a b)=T)
    (samples : encodeSquare (exactBoxSamples early a b T)=U)
    (check : memoCheckSquare early a b T U=true) :
    checkPair early a b=true := by
  have step := checked_square_lookup_exact samples
  unfold memoCheckSquare at check
  rw [step] at check
  exact checkPair_of_memo early a b T basis check

/-- Extra exact cache for the primitive/contact rows, permitting compact
portable reduction without flattening repeated nested coefficient code. -/
def exactBoxRows (early : Bool) (a b : Nat) : Nat → Nat → Interval :=
  constantRow Interval.ops early (fineBox a) (fineBox b)

def memoRows (early : Bool) (a b : Nat) (C : List (List Interval)) : Nat → Nat → Interval :=
  checkedLookup (pivotSize early) (exactBoxRows early a b) C

def pivotFromRows (early : Bool) (a b : Nat) (C : List (List Interval)) : Interval :=
  pivotDet Interval.ops early (memoRows early a b C)

def basisFromRows (early : Bool) (a b : Nat) (C : List (List Interval)) : Nat → Nat → Interval :=
  scaledBasis Interval.ops early (memoRows early a b C) (pivotFromRows early a b C)

def samplesFromRows (early : Bool) (a b : Nat) (C T : List (List Interval)) : Nat → Nat → Interval :=
  sampleSquare Interval.ops early fineBox a
    (checkedLookup (basisCount early) (basisFromRows early a b C) T)

def memoCheckAll (early : Bool) (a b : Nat) (C T U : List (List Interval)) : Bool :=
  (pivotFromRows early a b C).away &&
    (det4 Interval.ops (checkedSquareLookup (samplesFromRows early a b C T) U)).away

theorem checkPair_of_three_memos (early : Bool) (a b : Nat) (C T U : List (List Interval))
    (rows : encodeBasis (pivotSize early) (exactBoxRows early a b)=C)
    (basis : encodeBasis (basisCount early) (basisFromRows early a b C)=T)
    (samples : encodeSquare (samplesFromRows early a b C T)=U)
    (check : memoCheckAll early a b C T U=true) :
    checkPair early a b=true := by
  have rowsEq : memoRows early a b C=exactBoxRows early a b := checked_lookup_exact rows
  have pivotEq : pivotFromRows early a b C=exactBoxPivot early a b := by
    unfold pivotFromRows
    rw [rowsEq]
    rfl
  have basisEq : basisFromRows early a b C=exactBoxBasis early a b := by
    unfold basisFromRows
    rw [rowsEq,pivotEq]
    rfl
  have samplesEq : samplesFromRows early a b C T=exactBoxSamples early a b T := by
    unfold samplesFromRows
    rw [basisEq]
    rfl
  rw [basisEq] at basis
  rw [samplesEq] at samples
  unfold memoCheckAll at check
  rw [pivotEq,samplesEq] at check
  exact checkPair_of_two_memos early a b T U basis samples check

#print axioms checkPair_of_three_memos
#print axioms checkPair_of_two_memos

#print axioms checkPair_of_memo

end RKResearch.Certified.Graded.ERK12.QZeroSquare
end
