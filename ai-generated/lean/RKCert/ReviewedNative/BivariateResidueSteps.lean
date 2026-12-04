module

public import RKCert.ReviewedNative.IntegerPolyBivariateRootResidue

@[expose] public section
namespace RKResearch.Certified.IntegerPolyRootReplay.BivariateResidue
open IntegerPolyRootReplay.Kronecker

/-! ### Compositional check rule
A proof for a node consumes equalities for predecessor residues, not
the unreduced predecessor circuits. There are no new equations about
the original coefficient field. -/

structure Moduli where
  prime : ℤ
  diagonal : ZP
  innerDegree : ℕ
  opening : Tensor
  outerDegree : ℕ

def Moduli.reduced (m : Moduli) : Circuit→Tensor :=
  compute m.prime m.diagonal m.innerDegree m.opening m.outerDegree

def Moduli.normal (m : Moduli) : Tensor→Tensor :=
  normalized m.prime m.diagonal m.innerDegree m.opening m.outerDegree

theorem Moduli.reduced_add (m : Moduli) (a b : Circuit) {ra rb r : Tensor}
    (ha : m.reduced a=ra) (hb : m.reduced b=rb)
    (step : m.normal (plus ra rb)=r) : m.reduced (.add a b)=r := by
  change m.normal (plus (m.reduced a) (m.reduced b))=r
  rw [ha,hb]
  exact step

theorem Moduli.reduced_sub (m : Moduli) (a b : Circuit) {ra rb r : Tensor}
    (ha : m.reduced a=ra) (hb : m.reduced b=rb)
    (step : m.normal (minus ra rb)=r) : m.reduced (.sub a b)=r := by
  change m.normal (minus (m.reduced a) (m.reduced b))=r
  rw [ha,hb]
  exact step

theorem Moduli.reduced_mul (m : Moduli) (a b : Circuit) {ra rb r : Tensor}
    (ha : m.reduced a=ra) (hb : m.reduced b=rb)
    (step : m.normal (times ra rb)=r) : m.reduced (.mul a b)=r := by
  change m.normal (times (m.reduced a) (m.reduced b))=r
  rw [ha,hb]
  exact step

end RKResearch.Certified.IntegerPolyRootReplay.BivariateResidue
