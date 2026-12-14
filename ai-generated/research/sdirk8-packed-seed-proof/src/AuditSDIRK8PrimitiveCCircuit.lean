module

public import AuditSDIRK8PrimitiveAArm
public import MArmComplete
public import RKCert.ReviewedNative.SDIRK8PrimitiveCData

@[expose] public section

/-! Fixed, authored grouped-C operations. Each closed arithmetic fixture
pays at most one packed product. No grouped reciprocal is used. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness.PrimitiveC

open IntegerPolyRootReplay IntegerPolyRootReplay.ScaledResidueChain

def fixedResidue : ZP :=
  ([26,65,104,104,143,182] : List Int).foldr (fun k p => mul [-k,1] p) [-1]

def fixedLeaf : Value :=
  ⟨3456 * 13^3 * (Int.ofNat (IntegerGuard.D / 13))^9, fixedResidue⟩

def mulRow (a b : Value) (w : Nat) (k : Int) (q r : ZP) : Row :=
  ⟨⟨a.content*b.content*k,r⟩, .mul w k q⟩

def crossRow : Row := ⟨⟨crossCommon*crossLocal,crossResidue⟩,crossWitness⟩
def fixEdgeRow : Row :=
  mulRow fixedLeaf crossRow.out 832 fixEdgeLocal fixEdgeQuotient fixEdgeResidue
def aJoinRow : Row :=
  mulRow fixEdgeRow.out PrimitiveAArm.armOut 1856 aJoinLocal aJoinQuotient aJoinResidue
def fullJoinRow : Row :=
  mulRow aJoinRow.out PrimitiveMArm.armOut 2944 fullJoinLocal fullJoinQuotient fullJoinResidue

def crossEnv : List Value :=
  [PrimitiveMArm.differenceOut,PrimitiveAArm.differenceOut,fixedLeaf,
    PrimitiveAArm.armOut,PrimitiveMArm.armOut]
def crossOps : List Op := [.lin 0 1 1 (-1), .mul 2 5]
def crossRows : List Row := [crossRow,fixEdgeRow]
def aEnv : List Value := (crossEnv ++ [crossRow.out]) ++ [fixEdgeRow.out]
def aOps : List Op := [.mul 6 3]
def mEnv : List Value := aEnv ++ [aJoinRow.out]
def mOps : List Op := [.mul 7 4]

def digitBase : Int := 2^1184
def lowPart (a : Value) : Value :=
  ⟨a.content,a.residue.map (fun k => k % digitBase)⟩
def highPart (a : Value) : Value :=
  ⟨a.content*digitBase,a.residue.map (fun k => k / digitBase)⟩

def lowSquareRow : Row :=
  mulRow (lowPart fullJoinRow.out) (lowPart fullJoinRow.out) 2880
    lowSquareLocal lowSquareQuotient lowSquareResidue
def middleProductRow : Row :=
  mulRow (lowPart fullJoinRow.out) (highPart fullJoinRow.out) 2688
    middleProductLocal middleProductQuotient middleProductResidue
def highSquareRow : Row :=
  mulRow (highPart fullJoinRow.out) (highPart fullJoinRow.out) 2560
    highSquareLocal highSquareQuotient highSquareResidue
def squareLeadRow : Row := ⟨⟨squareLeadCommon*squareLeadLocal,squareLeadResidue⟩,squareLeadWitness⟩
def groupedRow : Row := ⟨⟨groupedCommon*groupedLocal,groupedResidue⟩,groupedWitness⟩

def loEnv : List Value := [lowPart fullJoinRow.out,highPart fullJoinRow.out]
def loOps : List Op := [.mul 0 0]
def mixEnv : List Value := loEnv ++ [lowSquareRow.out]
def mixOps : List Op := [.mul 0 1]
def hiEnv : List Value := mixEnv ++ [middleProductRow.out]
def hiOps : List Op := [.mul 1 1]
def sumEnv : List Value := hiEnv ++ [highSquareRow.out]
def sumOps : List Op := [.lin 2 3 1 2,.lin 5 4 1 1]
def sumRows : List Row := [squareLeadRow,groupedRow]

private theorem split_coeffs (b : Int) (p : ZP) :
    add (p.map (fun k => k % b)) (scale b (p.map (fun k => k / b))) = p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change (a % b + b*(a / b)) ::
      add (p.map (fun k => k % b)) (scale b (p.map (fun k => k / b))) = a :: p
    rw [Int.emod_add_mul_ediv, ih]

theorem read_split {K : Type*} [CommRing K] (y : K) (a : Value) :
    (lowPart a).read y + (highPart a).read y = a.read y := by
  have h := congrArg (fun p : ZP => eval p y) (split_coeffs digitBase a.residue)
  rw [eval_add, eval_scale] at h
  simp only [Value.read, lowPart, highPart, eval_scale, Int.cast_mul, mul_assoc]
  rw [← mul_add, h]

section
variable {K : Type*} [CommRing K] {y : K} {Q : ZP}

theorem read_sub (root : eval Q y = 0) {i j : Nat} {a b : Value} {r : Row}
    (ok : rowOK Q (.lin i j 1 (-1)) r.witness a b r.out) :
    r.out.read y = a.read y - b.read y := by
  simpa only [Op.applyValues, Int.cast_one, Int.cast_neg, one_mul, neg_mul,
    sub_eq_add_neg] using row_read root ok

theorem prefix_read (root : eval P y = 0)
    (hc : traceOK P crossEnv crossOps crossRows)
    (ha : traceOK P aEnv aOps [aJoinRow])
    (hm : traceOK P mEnv mOps [fullJoinRow]) :
    fullJoinRow.out.read y =
      fixedLeaf.read y * (PrimitiveMArm.differenceOut.read y - PrimitiveAArm.differenceOut.read y) *
        PrimitiveAArm.armOut.read y * PrimitiveMArm.armOut.read y := by
  have hd : rowOK P (.lin 0 1 1 (-1)) crossRow.witness
      PrimitiveMArm.differenceOut PrimitiveAArm.differenceOut crossRow.out := hc.1
  have hxa : rowOK P (.mul 2 5) fixEdgeRow.witness fixedLeaf crossRow.out fixEdgeRow.out := hc.2.1
  have hxb : rowOK P (.mul 6 3) aJoinRow.witness fixEdgeRow.out
      PrimitiveAArm.armOut aJoinRow.out := ha.1
  have hxc : rowOK P (.mul 7 4) fullJoinRow.witness aJoinRow.out
      PrimitiveMArm.armOut fullJoinRow.out := hm.1
  have u : fixEdgeRow.out.read y = fixedLeaf.read y * crossRow.out.read y := row_read root hxa
  have v : aJoinRow.out.read y = fixEdgeRow.out.read y * PrimitiveAArm.armOut.read y := row_read root hxb
  have w : fullJoinRow.out.read y = aJoinRow.out.read y * PrimitiveMArm.armOut.read y := row_read root hxc
  rw [w, v, u, read_sub root hd]

theorem square_read (root : eval P y = 0)
    (hl : traceOK P loEnv loOps [lowSquareRow])
    (hm : traceOK P mixEnv mixOps [middleProductRow])
    (hh : traceOK P hiEnv hiOps [highSquareRow])
    (hs : traceOK P sumEnv sumOps sumRows) :
    groupedRow.out.read y = (fullJoinRow.out.read y)^2 := by
  let a := lowPart fullJoinRow.out
  let b := highPart fullJoinRow.out
  have hl₁ : rowOK P (.mul 0 0) lowSquareRow.witness a a lowSquareRow.out := hl.1
  have hm₁ : rowOK P (.mul 0 1) middleProductRow.witness a b middleProductRow.out := hm.1
  have hh₁ : rowOK P (.mul 1 1) highSquareRow.witness b b highSquareRow.out := hh.1
  have hs₁ : rowOK P (.lin 2 3 1 2) squareLeadRow.witness
      lowSquareRow.out middleProductRow.out squareLeadRow.out := hs.1
  have hs₂ : rowOK P (.lin 5 4 1 1) groupedRow.witness
      squareLeadRow.out highSquareRow.out groupedRow.out := hs.2.1
  have h₁ : lowSquareRow.out.read y = a.read y * a.read y := row_read root hl₁
  have h₂ : middleProductRow.out.read y = a.read y * b.read y := row_read root hm₁
  have h₃ : highSquareRow.out.read y = b.read y * b.read y := row_read root hh₁
  have h₄ : squareLeadRow.out.read y = lowSquareRow.out.read y + 2*middleProductRow.out.read y := by
    simpa only [Op.applyValues, Int.cast_one, Int.cast_ofNat, one_mul] using row_read root hs₁
  have h₅ : groupedRow.out.read y = squareLeadRow.out.read y + highSquareRow.out.read y := by
    simpa only [Op.applyValues, Int.cast_one, one_mul] using row_read root hs₂
  have h₆ : a.read y + b.read y = fullJoinRow.out.read y := read_split y fullJoinRow.out
  rw [h₅, h₄, h₁, h₂, h₃, ← h₆]
  ring

end
end RKResearch.Certified.SDIRK8ACWordWitness.PrimitiveC
