module

public import RKCert.ReviewedNative.SmallIntegerRootResidue
public import RKCert.ReviewedNative.SDIRK8Split337NormCircuit
public import RKCert.ReviewedNative.SDIRK8Split337RootTransport
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock.Split337

open Polynomial IntegerPolyRootReplay IntegerPolyRootReplay.Packing

/-- One modular section. The numerical declarations verify the seven old
clock values, the three quadratic coefficients and the displayed inverse. -/
structure FibreData where
  diagonal : ℤ
  opener : ZP
  degree : ℕ
  inverse : ZP
  samples : Fin 7 → ZP
  quadratic : Fin 3 → ZP

def FibreData.small (d : FibreData) : Expr → ZP := SmallResidue.compute 337 d.opener d.degree

def FibreData.normRead (d : FibreData) : Expr :=
  Section3.normExpr (.atom (d.quadratic 0)) (.atom (d.quadratic 1)) (.atom (d.quadratic 2))
    (recoveredCoefficient (fun j=>.atom (d.samples j)))

theorem FibreData.inverse_at_root (d : FibreData)
    (hs : ∀j,d.small (rawSamples d.diagonal j)=d.samples j)
    (hq : ∀j,d.small (quadraticParts d.diagonal j)=d.quadratic j)
    (hi : d.small (.times (.atom d.inverse) d.normRead)=[1])
    {K : Type*} [Field K] (char : (337:K)=0) (u : K)
    (root : IntegerPolyRootReplay.eval d.opener u=0) :
    IntegerPolyRootReplay.eval d.inverse u*Legendre.FullFourth.norm (d.diagonal:K) u u=1 := by
  have hchar : ((337:ℤ):K)=0 := by simpa only [Int.cast_ofNat] using char
  have p (j : Fin 7) : IntegerPolyRootReplay.eval (d.samples j) u=Packing.read u (rawSamples d.diagonal j) := by
    have h := SmallResidue.correct 337 hchar root d.degree (rawSamples d.diagonal j)
    change IntegerPolyRootReplay.eval (d.small (rawSamples d.diagonal j)) u=_ at h
    rw [hs] at h
    exact h
  have q (i : Fin 3) : IntegerPolyRootReplay.eval (d.quadratic i) u=Packing.read u (quadraticParts d.diagonal i) := by
    have h := SmallResidue.correct 337 hchar root d.degree (quadraticParts d.diagonal i)
    change IntegerPolyRootReplay.eval (d.small (quadraticParts d.diagonal i)) u=_ at h
    rw [hq] at h
    exact h
  have cf (i : Fin 7) :
      Packing.read u (recoveredCoefficient (fun j=>.atom (d.samples j)) i)=
        Packing.read u (recoveredCoefficient (rawSamples d.diagonal) i) := by
    simp only [recoveredCoefficient,Packing.read,Section3.sum_value,p]
  have this : Packing.read u d.normRead=Packing.read u (nativeExpr d.diagonal) := by
    simp only [FibreData.normRead,nativeExpr,Section3.normExpr,Packing.read,Section3.power_read,Section3.side_value,q,cf]
  have actual := this.trans (nativeExpr_value char d.diagonal u)
  have h := SmallResidue.correct 337 hchar root d.degree (.times (.atom d.inverse) d.normRead)
  change IntegerPolyRootReplay.eval (d.small (.times (.atom d.inverse) d.normRead)) u=_ at h
  rw [hi] at h
  have one : IntegerPolyRootReplay.eval [1] u=(1:K) := by
    simp only [IntegerPolyRootReplay.eval,Int.cast_one,mul_zero,add_zero]
  rw [one] at h
  change (1:K)=IntegerPolyRootReplay.eval d.inverse u*Packing.read u d.normRead at h
  rw [actual] at h
  exact h.symm

local instance : Fact (Nat.Prime 337) := ⟨by norm_num⟩

theorem FibreData.coprime (d : FibreData)
    (hs : ∀j,d.small (rawSamples d.diagonal j)=d.samples j)
    (hq : ∀j,d.small (quadraticParts d.diagonal j)=d.quadratic j)
    (hi : d.small (.times (.atom d.inverse) d.normRead)=[1]) :
    IsCoprime (IntegerPolyRootReplay.eval d.opener (X:ResidueField[X])) (normPoly (d.diagonal:ResidueField)) := by
  apply coprime_of_root_nonzero
  intro K _ char u root h
  have e := d.inverse_at_root hs hq hi char u root
  rw [h,mul_zero] at e
  exact zero_ne_one e

end RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock.Split337
