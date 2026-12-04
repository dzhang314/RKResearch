module

public import RKCert.ReviewedNative.SDIRK8SilentNodalElimination
import Mathlib.Tactic.Ring

@[expose] public section

/-! A common integer arithmetic circuit for both seven-node loci, retaining
the order of the terminal quadrature factors. -/
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.Silent
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing Bivariate GridCircuit
variable {K : Type*} [Field K]

def cst (n : ℕ) : Circuit := .atom [.atom [(n:ℤ)]]
def endQ (two : Bool) : Circuit := .atom [.atom [0,if two then 2 else 1]]
def clock7 : Circuit := .atom [.atom [1,-1],.atom [0,-2]]
def clock8 : Circuit := .atom [.atom [1,-1],.atom [0,-1]]
def clock9 : Circuit := .atom [.atom [1,-1]]

theorem cst_read (g v : K) (n : ℕ) : atPoint g v (cst n)=(n:K):=by
  simp [cst,atPoint,Bivariate.value,Packing.read,IntegerPolyRootReplay.eval]
theorem endQ_read (g v : K) (two : Bool) :
    atPoint g v (endQ two)=(if two then 2*g else g):=by
  cases two <;> simp [endQ,atPoint,Bivariate.value,Packing.read,IntegerPolyRootReplay.eval]; ring
theorem small_reads (g v : K) :
    atPoint g v clock7=1-g*(1+2*v) ∧ atPoint g v clock8=1-g*(1+v) ∧ atPoint g v clock9=1-g:=by
  simp [clock7,clock8,clock9,atPoint,Bivariate.value,Packing.read,IntegerPolyRootReplay.eval]
  constructor
  · ring
  constructor <;> ring

def firstCircuit (d : CellData) (b : Bool) (k : Kind) : Circuit :=
  .minus (.times (endCircuit d false .hop false false) (endCircuit d b k true false))
    (.times (endCircuit d b .hop true false) (endCircuit d false k false false))

theorem firstCircuit_read (d : CellData) (b : Bool) (k : Kind) (g v : K) :
    atPoint g v (firstCircuit d b k)=first d g v (if b then 1 else 0) k := by
  simp only [firstCircuit,atPoint,Fifth.end_cell,first,Bool.false_eq_true,ite_false]

def clearedCircuit : List (Circuit×Circuit) → ℕ → Circuit
  | [],n=>cst (840/n)
  | (a,d)::tail,n=>.minus (.times d (clearedCircuit tail (n+1))) (.times a (clearedCircuit tail n))

def pairsAt (g v : K) : List (Circuit×Circuit) → List (K×K)
  | []=>[]
  | (a,d)::tail=>(atPoint g v a,atPoint g v d)::pairsAt g v tail

theorem clearedCircuit_read (g v : K) (w : List (Circuit×Circuit)) (k : ℕ) :
    atPoint g v (clearedCircuit w k)=AffineNodal.cleared (pairsAt g v w) k := by
  induction w generalizing k with
  | nil=>simp only [clearedCircuit,cst_read,pairsAt,AffineNodal.cleared]
  | cons p w ih=>
    obtain ⟨a,d⟩:=p
    simp only [clearedCircuit,atPoint,ih,pairsAt,AffineNodal.cleared]

def tailCircuit (d : CellData) (two : Bool) : List (Circuit×Circuit) :=
  [(endQ two,cst 1),(Fifth.firstRowCross d .clock,Fifth.firstRowCross d .mass),
    (clock7,cst 1),(clock8,cst 1),(clock9,cst 1)]

theorem tailCircuit_read (d : CellData) (g v : K) (two : Bool) (k : ℕ) :
    atPoint g v (clearedCircuit (tailCircuit d two) k)=
      AffineNodal.cleared (tail d g v (if two then 2*g else g)) k := by
  rw [clearedCircuit_read]
  simp only [tailCircuit,pairsAt,tail,endQ_read,Fifth.firstRowCross_read,cst_read,Nat.cast_one,
    (small_reads g v).1,(small_reads g v).2.1,(small_reads g v).2.2,column]

def coeffCircuit (r : ℕ) (d₀ d₁ c₀ c₁ t₁ t₂ t₃ : Circuit) : Circuit :=
  match r with
  | 0=>.minus (.times d₀ (.minus t₃ t₂)) (.times c₀ (.minus t₂ t₁))
  | 1=>.minus (.minus (.plus (.times d₁ (.minus t₃ t₂)) (.times d₀ t₂))
      (.times c₁ (.minus t₂ t₁))) (.times c₀ t₁)
  | _=>.minus (.times d₁ t₂) (.times c₁ t₁)

theorem coeffCircuit_read (r : ℕ) (g v : K) (d₀ d₁ c₀ c₁ t₁ t₂ t₃ : Circuit) :
    atPoint g v (coeffCircuit r d₀ d₁ c₀ c₁ t₁ t₂ t₃)=
      coeff r (atPoint g v d₀) (atPoint g v d₁) (atPoint g v c₀) (atPoint g v c₁)
        (atPoint g v t₁) (atPoint g v t₂) (atPoint g v t₃) := by
  rcases r with _|_|r <;> rfl

def coeffGate (d : CellData) (r : ℕ) (x y z : Outer) : Circuit :=
  let D:=firstCircuit d false .mass
  let C:=firstCircuit d false .clock
  coeffCircuit r D (.minus (firstCircuit d true .mass) D) C (.minus (firstCircuit d true .clock) C)
    (.atom x) (.atom y) (.atom z)

theorem coeffGate_read (d : CellData) (g v q : K) (r : ℕ) (x y z : Outer)
    (e₁ : Bivariate.value g v x=AffineNodal.cleared (tail d g v q) 1)
    (e₂ : Bivariate.value g v y=AffineNodal.cleared (tail d g v q) 2)
    (e₃ : Bivariate.value g v z=AffineNodal.cleared (tail d g v q) 3) :
    atPoint g v (coeffGate d r x y z)=coeffAt d g v q r:=by
  simp only [coeffGate,coeffCircuit_read,atPoint,firstCircuit_read,Bool.false_eq_true,
    ite_false,ite_true,e₁,e₂,e₃,coeffAt]

def eliCircuit (d : CellData) (x y z : Outer) : Circuit :=
  let s:=detCircuit d false .hop
  let l:=.minus (detCircuit d true .hop) s
  .plus (.minus (.times (.times l l) (.atom x)) (.times (.times s l) (.atom y)))
    (.times (.times s s) (.atom z))

theorem eliCircuit_read (d : CellData) (g v q : K) (x y z : Outer)
    (e₀ : Bivariate.value g v x=coeffAt d g v q 0)
    (e₁ : Bivariate.value g v y=coeffAt d g v q 1)
    (e₂ : Bivariate.value g v z=coeffAt d g v q 2) :
    atPoint g v (eliCircuit d x y z)=eliminated d g v q:=by
  simp only [eliCircuit,atPoint,detCircuit_read,Bool.false_eq_true,ite_false,ite_true,e₀,e₁,e₂,
    eliminated,pow_two]

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.Silent
