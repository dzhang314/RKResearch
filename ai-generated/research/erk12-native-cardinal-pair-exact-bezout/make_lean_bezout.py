"""Render exact cofactor data as a bounded symbolic Lean certificate."""
import json
from pathlib import Path
d=json.loads(Path(__file__).with_name("bezout-data.json").read_text())
template=r"""module
public import RKCert.ReviewedNative.GradedPrimitives
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.CardinalPair

variable {R : Type*} [CommRing R]

def originalLobattoClockD (z : R) : R :=
  132*z^5-330*z^4+300*z^3-120*z^2+20*z-1

def monicScaledClockD (z : R) : R :=
  z^5-330*z^4+300*132*z^3-120*132^2*z^2+20*132^3*z-132^4

def cardinalQ3 (s : R) : R := s-330
def cardinalQ2 (s : R) : R := s*cardinalQ3 s+300*132
def cardinalQ1 (s : R) : R := s*cardinalQ2 s-120*132^2
def cardinalQ0 (s : R) : R := s*cardinalQ1 s+20*132^3

def reducedCardinalPair (s t : R) : R :=
  30*cardinalQ0 s+20*cardinalQ1 s*t+15*cardinalQ2 s*t^2+
    12*cardinalQ3 s*t^3+10*t^4

def clearedCardinalPair (s t : R) : R := 7*t^2*reducedCardinalPair s t

def bezoutTarget : ℕ := @TARGET@

@COFACTORS@

/-- Explicit exact integer equation, prior to any field or
characteristic-zero hypothesis. No executable-evaluator axiom. -/
theorem cardinal_pair_exact_bezout (s t : R) :
    reducedCardinalPair s t * cofactorU s t+
      monicScaledClockD s * cofactorV s t +
      monicScaledClockD t * cofactorW s t=(bezoutTarget:R) := by
  simp only [reducedCardinalPair,cardinalQ0,cardinalQ1,cardinalQ2,cardinalQ3,
    monicScaledClockD,cofactorU,cofactorV,cofactorW,bezoutTarget]
  ring

/-- The two actual root equations and the nonzero cleared denominator
exclude zeros of the genuine primitive numerator on **all** ordered pairs,
diagonal and off-diagonal. The field only needs characteristic zero. -/
theorem cleared_cardinal_pair_nonzero {K : Type*} [Field K] [CharZero K] {s t : K}
    (hs : monicScaledClockD s=0) (ht : monicScaledClockD t=0) :
    clearedCardinalPair s t≠0 := by
  have clear : (bezoutTarget:K)≠0 := Nat.cast_ne_zero.mpr (by decide)
  have reduced : reducedCardinalPair s t≠0 := by
    intro zero
    have paid := cardinal_pair_exact_bezout s t
    simp only [hs,ht,zero,zero_mul,zero_add] at paid
    exact clear paid.symm
  have tn : t≠0 := by
    intro z
    subst t
    norm_num [monicScaledClockD] at ht
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 tn)) reduced

#print axioms cardinal_pair_exact_bezout
#print axioms cleared_cardinal_pair_nonzero

end RKResearch.Certified.Graded.ERK12.CardinalPair
end
"""
def render(name):
    rows=[]
    for i,j,a in d[name]:
        f = [str(a) if a>0 else f"({a})"]
        for n,k in (("s",i),("t",j)):
            if k:
                f.append(n if k==1 else f"{n}^{k}")
        rows.append("*".join(f))
    groups=[" + ".join(rows[i:i+2]) for i in range(0,len(rows),2)]
    return f"def cofactor{name} (s t : R) : R :=\n  " + " +\n  ".join(groups)
print(template.replace("@TARGET@",str(d["target"])).replace("@COFACTORS@",
      "\n\n".join(render(s) for s in "UVW")))
