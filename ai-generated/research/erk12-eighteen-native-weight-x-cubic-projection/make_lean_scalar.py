"""Generate deterministic module-style Lean leaves for literal scalar identities.

The independent exact JSON is unchanged. The new generated sources prove their
symbolic arithmetic in Lean; Python is not an axiom in them.
"""
from pathlib import Path
import argparse
import json
import sympy as s

base = Path(__file__).resolve().parent
receipt = base / "certificate.json"
if not receipt.is_file():
    receipt = base.parent / "erk12-eighteen-minimum-live-two-jacobi-linear-bezout" / "certificate.json"
data = json.loads(receipt.read_text())

HEAD = """module
{imports}

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WeightXCubic

{opening}
noncomputable section
"""

TAIL = """
end
end RKResearch.Certified.Graded.ERK12.WeightXCubic
end
"""

def poly(co, variable):
    terms = []
    for i, c in enumerate(co):
        if not c:
            continue
        num = str(c) if c > 0 else f"({c})"
        if i == 0:
            terms.append(num)
        elif i == 1:
            terms.append(f"{num}*{variable}")
        else:
            terms.append(f"{num}*{variable}^{i}")
    return " + ".join(terms) or "0"

def defpoly(name, co, var="x"):
    return f"def {name} ({var} : R) : R :=\n  {poly(co, var)}\n\n"

def define_rows(name, rows):
    n = len(rows)
    out = "".join(defpoly(f"{name}C{i}", co) for i, co in enumerate(rows))
    rhs = "+".join(f"{name}C{i} x" + ("" if not i else "*u"+(f"^{i}" if i>1 else "")) for i in range(n))
    return out+f"def {name} (x u : R) : R := {rhs}\n\n"

def data_source():
    src = HEAD.format(imports="public import RKCert.ReviewedNative.GradedPrimitives", opening="")
    src += "variable {R : Type*} [CommRing R]\n\n"
    src += defpoly("j5", data["jacobi"][0]) + defpoly("j6", data["jacobi"][1])
    src += defpoly("j5Bez", data["jacobi_bezout"]["a"]) + defpoly("j6Bez", data["jacobi_bezout"]["b"])
    src += f"def jacobiConst : ℕ := {data['jacobi_bezout']['constant']}\n\n"
    for name, rows in zip(("e0","e1","e2"), data["remainder"]):
        src += define_rows(name, rows)
    for name, rows in zip(("d1","d2"), data["quadratics"]):
        src += define_rows(name, rows)
    src += "def ell (x : R) : R := -(33:R)*x^4*j5 x\n\n"
    src += defpoly("N", data["linear_right"])
    src += defpoly("F30", data["projected"][0]) + defpoly("G20", data["projected"][1])
    src += defpoly("fBez", data["projected_bezout"]["a"]) + defpoly("gBez", data["projected_bezout"]["b"])
    src += f"def projectedConst : ℕ := {data['projected_bezout']['constant']}\n"
    return src + TAIL

def bezout_source():
    return HEAD.format(imports="""public import ERK12WeightXCubicScalarData
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum""", opening="") + """
variable {R : Type*} [CommRing R]

theorem weight_x_j5_j6_bezout (x : R) :
    j5 x*j5Bez x+j6 x*j6Bez x=(jacobiConst:R) := by
  simp only [j5,j6,j5Bez,j6Bez,jacobiConst]
  ring

/-- Exact integer Bézout, valid before choosing a coefficient field.
The kernel checks the polynomial identity, not just a sampled evaluation. -/
theorem weight_x_projected_bezout (x : R) :
    F30 x*fBez x+G20 x*gBez x=(projectedConst:R) := by
  simp only [F30,G20,fBez,gBez,projectedConst]
  ring

theorem weight_x_j5_of_pencil_root_ne_zero {K : Type*} [Field K] [CharZero K]
    {x τ : K} (root : (1716:K)⁻¹*j6 x+τ*j5 x=0) : j5 x≠0 := by
  intro gone
  rw [gone,mul_zero,add_zero] at root
  have six := (mul_eq_zero.mp root).resolve_left (inv_ne_zero (by norm_num))
  have b := weight_x_j5_j6_bezout x
  rw [gone,six,zero_mul,zero_mul,zero_add] at b
  exact (Nat.cast_ne_zero.mpr (by decide) : (jacobiConst:K)≠0) b.symm

theorem weight_x_projected_no_common_root {K : Type*} [Field K] [CharZero K] {x : K}
    (f : F30 x=0) (g : G20 x=0) : False := by
  have b := weight_x_projected_bezout x
  rw [f,g,zero_mul,zero_mul,zero_add] at b
  exact (Nat.cast_ne_zero.mpr (by decide) : (projectedConst:K)≠0) b.symm

#print axioms weight_x_projected_bezout
#print axioms weight_x_j5_of_pencil_root_ne_zero
#print axioms weight_x_projected_no_common_root
""" + TAIL

def projection_source():
    return HEAD.format(imports="""public import ERK12WeightXCubicScalarData
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum""", opening="") + """
variable {R : Type*} [CommRing R]

theorem weight_x_d1 (x u : R) : d1 x u=e1 x u+36*x*e0 x u := by
  simp only [d1,d1C0,d1C1,d1C2,e1,e1C0,e1C1,e1C2,e1C3,e0,e0C0,e0C1,e0C2,e0C3]
  ring

theorem weight_x_d2 (x u : R) : d2 x u=e2 x u-9*x^2*e0 x u := by
  simp only [d2,d2C0,d2C1,d2C2,e2,e2C0,e2C1,e2C2,e2C3,e0,e0C0,e0C1,e0C2,e0C3]
  ring

theorem weight_x_linear (x u : R) : 3*d2 x u+2*x*d1 x u=ell x*u-N x := by
  simp only [d2,d2C0,d2C1,d2C2,d1,d1C0,d1C1,d1C2,ell,N,j5]
  ring

theorem weight_x_clear_F (x : R) :
    e0C0 x*(ell x)^3+e0C1 x*N x*(ell x)^2+e0C2 x*(N x)^2*ell x+e0C3 x*(N x)^3
      =77*j5 x*F30 x := by
  simp only [e0C0,e0C1,e0C2,e0C3,N,ell,j5,F30]
  ring

theorem weight_x_clear_G (x : R) :
    d1C0 x*(ell x)^2+d1C1 x*N x*ell x+d1C2 x*(N x)^2
      =693*x^2*j5 x*G20 x := by
  simp only [d1C0,d1C1,d1C2,N,ell,j5,G20]
  ring

/-- Division-free identities first; only the two actual nonzero
guard factors are canceled. No leading coefficient is assumed by fiat. -/
theorem weight_x_project_of_zero_rows {K : Type*} [Field K] [CharZero K] {x u : K}
    (xNe : x≠0) (jNe : j5 x≠0) (h0 : e0 x u=0) (h1 : e1 x u=0) (h2 : e2 x u=0) :
    F30 x=0 ∧ G20 x=0 := by
  have hd1 : d1 x u=0 := by rw [weight_x_d1,h1,h0,mul_zero,add_zero]
  have hd2 : d2 x u=0 := by rw [weight_x_d2,h2,h0,mul_zero,sub_zero]
  have solve := weight_x_linear x u
  rw [hd1,hd2,mul_zero,mul_zero,add_zero] at solve
  have s : ell x*u=N x := sub_eq_zero.mp solve.symm
  have F := weight_x_clear_F x
  rw [←s] at F
  have ee : e0C0 x*(ell x)^3+e0C1 x*(ell x*u)*(ell x)^2+
      e0C2 x*(ell x*u)^2*ell x+e0C3 x*(ell x*u)^3=(ell x)^3*e0 x u := by
    simp only [e0]
    ring
  rw [ee,h0,mul_zero] at F
  have G := weight_x_clear_G x
  rw [←s] at G
  have de : d1C0 x*(ell x)^2+d1C1 x*(ell x*u)*ell x+
      d1C2 x*(ell x*u)^2=(ell x)^2*d1 x u := by
    simp only [d1]
    ring
  rw [de,hd1,mul_zero] at G
  refine ⟨(mul_eq_zero.mp F.symm).resolve_left (mul_ne_zero (by norm_num) jNe),?_⟩
  exact (mul_eq_zero.mp G.symm).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 xNe)) jNe)

#print axioms weight_x_project_of_zero_rows
""" + TAIL

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--out", type=Path, required=True)
    ns = ap.parse_args()
    chunks = {
        "ERK12WeightXCubicScalarData.lean": data_source(),
        "ERK12WeightXCubicBezout.lean": bezout_source(),
        "ERK12WeightXCubicProjectionIdentities.lean": projection_source(),
    }
    for name, doc in chunks.items():
        out = ns.out / name
        if ns.check:
            assert out.read_text() == doc, name
        else:
            out.write_text(doc)
    print("Generated exact scalar data, two Bézout identities, and the linear projection leaves.")
