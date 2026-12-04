module

public import RKCert.ReviewedNative.SDIRK8SingleVerticalSexticCircuit
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic
open GradedPathHeight.MiddlePencil IntegerPolyRootReplay.Packing.GridCircuit
variable {K : Type*} [Field K]

def modelDet (d : CellData) (k : Kind) (g v a : K) : K := detTwo (modelTable d g v a k)

def detCircuit (d : CellData) (b : Bool) (k : Kind) : Circuit := determinant (endCircuit d b k)

theorem detCircuit_read (d : CellData) (b : Bool) (k : Kind) (g v : K) :
    atPoint g v (detCircuit d b k)=modelDet d k g v (if b then 1 else 0) := by
  change detTwo ((fun k i j => atPoint g v (endCircuit d b k i j)) k) = _
  rw [end_read]
  rfl

/-- The ordinary mass determinant, not the mixed mass/strict determinant. -/
def massStrictCircuit (d : CellData) : Circuit :=
  .minus (.times (detCircuit d true .hop) (detCircuit d false .mass))
    (.times (detCircuit d false .hop) (detCircuit d true .mass))

def massStrict (d : CellData) (g v : K) : K :=
  modelDet d .hop g v 1 * modelDet d .mass g v 0 -
    modelDet d .hop g v 0 * modelDet d .mass g v 1

theorem massStrict_read (d : CellData) (g v : K) :
    atPoint g v (massStrictCircuit d)=massStrict d g v := by
  simp only [massStrictCircuit,atPoint,detCircuit_read,massStrict]
  rfl

/-- The regular mark occurs in the second row only. -/
theorem modelDet_affine (d : CellData) (k : Kind) (g v a : K) (fixed : ∀ j,d k false j true=[]) :
    modelDet d k g v a = modelDet d k g v 0 + a*(modelDet d k g v 1 - modelDet d k g v 0) := by
  simp only [modelDet,detTwo,modelTable,fixed,IntegerPolyRootReplay.Packing.Bivariate.value]
  ring

/-- At an actual strict root the affine resultant is the strict slope times the ordinary mass. -/
theorem mass_live_at_strict (d : CellData) (g v a : K)
    (tfix : ∀ j,d .hop false j true=[]) (mfix : ∀ j,d .mass false j true=[])
    (strict : modelDet d .hop g v a = 0) (live : massStrict d g v ≠ 0) :
    modelDet d .mass g v a ≠ 0 := by
  have t0 := (modelDet_affine d .hop g v a tfix).symm.trans strict
  have e : massStrict d g v =
      (modelDet d .hop g v 1 - modelDet d .hop g v 0)*modelDet d .mass g v a := by
    calc
      _ = (modelDet d .hop g v 1-modelDet d .hop g v 0)*modelDet d .mass g v a -
          (modelDet d .mass g v 1-modelDet d .mass g v 0)*
          (modelDet d .hop g v 0+a*(modelDet d .hop g v 1-modelDet d .hop g v 0)) := by
        rw [modelDet_affine d .mass g v a mfix]
        unfold massStrict
        ring
      _ = _ := by rw [t0,mul_zero,sub_zero]
  intro zero
  exact live (by rw [e,zero,mul_zero])

theorem literal_mass (front : Bool) (g t u a : K) :
    detTwo (litCell front g t u a .mass) =
      (40320:K)^2* detTwo (orientedTable front g t u (if front then 1-a else a) []) := by
  cases front <;> simp [detTwo,litCell,signCell,kindWord] <;> ring

theorem unscaled_mass_live (d : CellData) (front : Bool) (g t u v a : K)
    (tab : ∀ z,litCell front g t u z = modelTable d g v z)
    (zero : gateAt .strict front g t u (if front then 1-a else a) = 0)
    (paid : modelDet d .hop g v a=0 → modelDet d .mass g v a ≠ 0) :
    detTwo (orientedTable front g t u (if front then 1-a else a) []) ≠ 0 := by
  have strict : matrixGate (litCell front g t u a) .strict=0 := by
    rw [gate_is_original]
    cases front with
    | false =>
      change (40320:K)^2*gateAt .strict false g t u a=0
      rw [show gateAt .strict false g t u a=0 from zero,mul_zero]
    | true =>
      change (40320:K)^2*gateAt .strict true g t u (1-a)=0
      rw [show gateAt .strict true g t u (1-a)=0 from zero,mul_zero]
  rw [tab a] at strict
  have nz := paid strict
  have e := literal_mass front g t u a
  rw [tab a] at e
  intro bad
  exact nz (e.trans (by rw [bad,mul_zero]))

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic
