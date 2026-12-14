module

public import MArmGatePair
public import MArmGatePrefix
import all RKCert.ReviewedNative.SDIRK8CenteredArmCircuit

public section

namespace RKResearch.Certified.IntegerPolyRootReplay.ScaledResidueChain.CenteredArm

/-- The prefix by itself reads the signed triple, even when c reads zero. -/
theorem triple_read {K : Type*} [CommRing K] {x : K} {P : ZP}
    (root : eval P x = 0) (w s p c : Value) (d g : Row)
    (ok : traceOK P [w,s,p,c] tailPrefix [d,g]) :
    g.out.read x = p.read x * (w.read x - s.read x) := by
  have hd : rowOK P (.lin 0 1 1 (-1)) d.witness w s d.out := ok.1
  have hg : rowOK P (.mul 2 4) g.witness p d.out g.out := ok.2.1
  have hp : g.out.read x = p.read x * d.out.read x := row_read root hg
  rw [hp, sub_read root hd]

end RKResearch.Certified.IntegerPolyRootReplay.ScaledResidueChain.CenteredArm

namespace RKResearch.Certified.SDIRK8ACWordWitness.PrimitiveMArm

open IntegerPolyRootReplay IntegerPolyRootReplay.ScaledResidueChain
variable {K : Type*} [CommRing K] {y : K}

theorem eval_pair (root : eval P y = 0) :
    pairOut.read y = ((fixedLeaf 1).read y - squareOut.read y) *
      ((fixedLeaf 4).read y - squareOut.read y) :=
  CenteredArm.pair_read root (fixedLeaf 1) (fixedLeaf 4) squareOut
    leftRow rightRow pairRow pair_checked

theorem eval_triple (root : eval P y = 0) :
    tripleOut.read y = pairOut.read y * ((fixedLeaf 7).read y - squareOut.read y) :=
  CenteredArm.triple_read root (fixedLeaf 7) squareOut pairOut centerLeaf
    differenceRow tripleRow prefix_checked

#print axioms CenteredArm.triple_read
#print axioms eval_pair
#print axioms eval_triple
end RKResearch.Certified.SDIRK8ACWordWitness.PrimitiveMArm
