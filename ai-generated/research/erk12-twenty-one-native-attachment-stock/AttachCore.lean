module

public import QuadPacked
public import FrontInt
public import ClockData
public import RawMass
public import RootData

/-! The exact arithmetic expressions to be checked. The matrix tail,
clocks, output weights, and forward decoder are the physical ones. -/

@[expose] public section
namespace ERK12Native.Attach
open Lean.Grind QuadPacked
attribute [local instance] Lean.Grind.Ring.intCast
open ERK12Native.Root
noncomputable section

def oneRead : Reading := ⟨([1],[]),1⟩
def zeroRead : Reading := ⟨zpair,1⟩

def sourceRow (i j : Nat) : Reading :=
  ⟨(RawFold.raw i).terms[j]?.getD zpair,(RawFold.raw i).den⟩

def tail (i j : Nat) : Reading := sourceRow (9+i) (9+j)

def tailWeight (i : Nat) : Reading := ⟨RawFold.rawB.terms[9+i]?.getD zpair,RawFold.rawB.den⟩

def rawClockId (i : Nat) : Nat :=
  Physical.cid (RawFold.label (9+i))

def rawClock (i : Nat) : Reading := Physical.clk (rawClockId i)

def headD (k j : Nat) : Int :=
  HeadReplay.atC (HeadReplay.decoder[k]?.getD []) j

def product (a b : Reading) : Fmt := Fmt.mul s2Den s2Num (Fmt.of a) (Fmt.of b)
def scaled (a : Reading) (p q : Int) : Fmt := (Fmt.of a).scale p q

abbrev Powers := Nat→Nat→Reading

def momentTerms (pw : Powers) (i k : Nat) (cols : List Nat) : List Fmt :=
  scaled (pw (rawClockId i) (k+1)) 1 (Int.ofNat (k+1)) ::
    (cols.map fun j=>(product (tail i j) (pw (rawClockId j) k)).scale (-1) 1)

def entryTerms (U : Nat→Nat→Reading) (i j : Nat) : List Fmt :=
  (List.range 5).map fun k=>scaled (U i k) (headD k j) 2

def withShares (a : List Fmt) (ks : List Int) : List Share :=
  List.zipWith (fun f k=>(⟨f,k⟩:Share)) a ks

def withSharesOK (a : List Fmt) (ks : List Int) (den : Int) : Bool :=
  (a.length==ks.length) && shareOK den (withShares a ks)

def checkSupport (i : Nat) (ls : List Nat) : Bool :=
  decide ls.Nodup &&
  ls.all (· < 20) &&
  (List.range 20).all fun j=>if ls.contains j then true else (tail i j).eqCheck zeroRead

def clockPrimitiveCheck (c : Nat) (p q : Reading) (cc : CellCert) : Bool :=
  ((0 < p.den) && (0 < q.den)) &&
  cc.check rootPoly (product (Physical.clk c) p) (Fmt.of q)

def momentCheck (pw : Powers) (i k : Nat) (ls : List Nat)
    (v : Reading) (den : Int) (ks : List Int) (cc : CellCert) : Bool :=
  let a := momentTerms pw i k ls
  (0 < v.den) && withSharesOK a ks den &&
     cc.check rootPoly (share den (withShares a ks)) (Fmt.of v)

def entryCheck (U : Nat→Nat→Reading) (i j : Nat)
    (den : Int) (ks : List Int) (cc : CellCert) : Bool :=
  let a := entryTerms U i j
  withSharesOK a ks den &&
    cc.check rootPoly (share den (withShares a ks)) (Fmt.of (sourceRow (9+i) j))

def invCheck (i : Nat) (inv : Reading) (cc : CellCert) : Bool :=
  (0 < inv.den) && cc.check rootPoly (product (tailWeight i) inv) (Fmt.of oneRead)

structure Recipe where
  den : Int
  scale : List Int
  cert : CellCert

structure RowPacket where
  support : List Nat
  values : List Reading
  momentCerts : List Recipe
  entryCerts : List Recipe

def recipeDefault : Recipe := ⟨1,[],⟨⟨1,1,[]⟩,⟨1,1,[]⟩⟩⟩
def RowPacket.val (x : RowPacket) (k : Nat) : Reading := x.values[k]?.getD zeroRead
def RowPacket.mCert (x : RowPacket) (k : Nat) : Recipe := x.momentCerts[k]?.getD recipeDefault
def RowPacket.eCert (x : RowPacket) (j : Nat) : Recipe := x.entryCerts[j]?.getD recipeDefault
def RowPacket.check (x : RowPacket) (pw : Powers) (i : Nat) : Bool :=
  checkSupport i x.support &&
  ((List.range 5).all fun k =>
    let z := x.mCert k
    momentCheck pw i k x.support (x.val k) z.den z.scale z.cert) &&
  ((List.range 9).all fun j =>
    let z := x.eCert j
    entryCheck (fun _ k=>x.val k) i j z.den z.scale z.cert)

theorem attach_share_values {K : Type u} [Field K]
    (v s : K) (a : List Fmt) (ks : List Int) (den : Int)
    (hd : (Int.cast den:K)≠0)
    (hguard : ∀ t∈withShares a ks, (Int.cast t.f.den:K)≠0 ∧ t.f.den*t.multiple=den)
    (hl : a.length=ks.length) :
    (share den (withShares a ks)).value v s=(a.map (fun x=>x.value v s)).sum := by
  rw [share_value v s den _ hd hguard]
  congr 1
  induction a generalizing ks with
  | nil => rfl
  | cons x xs ih =>
    cases ks with
    | nil => simp at hl
    | cons k ks =>
      simp only [List.length_cons,Nat.succ.injEq] at hl
      have hh := ih ks (fun t ht=>hguard t (List.mem_cons_of_mem _ ht)) hl
      exact congrArg (List.cons (x.value v s)) hh

end
end ERK12Native.Attach

#print axioms ERK12Native.Attach.attach_share_values
