"""Emit the six small exact saturation identities with integer quotients."""
import ast, io, os, runpy
from contextlib import redirect_stdout
from pathlib import Path
from flint import fmpz_mpoly_ctx

here=Path(__file__).resolve().parent
with redirect_stdout(io.StringIO()):
    ns=runpy.run_path(os.environ["P34_SATURATE"])
D=ns["D"]
Z=fmpz_mpoly_ctx.get(('g','u'));g,u=Z.gens()

def packed(f):
    T={k:int(v) for k,v in f.to_dict().items()}
    rows=[]
    for j in range(f.degrees()[1]+1):
        row=[T.get((i,j),0) for i in range(f.degrees()[0]+1)]
        while row and row[-1]==0:row.pop()
        rows.append(row)
    return rows
def monomials(c,x):
    return sum(int(v)*x**i for i,v in enumerate(c))
P,H,Q,C,M=[],[],[],[],[]
for q,m,s,h in ns["data"]:
    F=monomials(q,g)
    H0=sum(monomials(hj,g)*u**j for j,hj in enumerate(h))
    Q0,R0=divmod(s*D-u**m[0]*(u-1)**m[1]*(u-2)**m[2]*H0,F)
    assert not R0 and Q0*F+u**m[0]*(u-1)**m[1]*(u-2)**m[2]*H0==s*D
    P.append(q);H.append(packed(H0));Q.append(packed(Q0));C.append(s); M.append(m)

coeff=packed(D)
known_p32=here.parent.parent/"recovered-sdirk8-p32/src/SDIRK8EqualOpeningReflectionFactor.lean"
if known_p32.is_file():
    s=known_p32.read_text().split("def carrierCoefficients : List ZP :=",1)[1].split("\ndef carrier ",1)[0]
    assert ast.literal_eval(s.strip())==coeff

def seq(data):
    return "![\n  "+",\n  ".join(str(x).replace(" ","")for x in data)+"]"

target=here/"SDIRK8Split337SaturationData.lean"
head="""module

public import RKCert.ReviewedNative.SDIRK8ClockKroneckerTensor
import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock.Split337

open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker KroneckerSource
local infixl:65 " ⊞ " => Circuit.add
local infixl:70 " ⊠ " => Circuit.mul

/-- Canonical equal-opening primitive carrier, in ascending opening and
diagonal degrees. This is not a quadratic stage defect. -/
def carrierData : List ZP := """+str(coeff).replace(" ","")+"\n"
head+="\ndef diagonalData : Fin 6→ZP := "+seq(P)+"\n"
head+="\ndef openingData : Fin 6→List ZP := "+seq(H)+"\n"
head+="\ndef quotientData : Fin 6→List ZP := "+seq(Q)+"\n"
head+="\ndef openingPowers0 : Fin 6→ℕ := !"+str([m[0]for m in M]).replace(" ","")+"\n"
head+="def openingPowers1 : Fin 6→ℕ := !"+str([m[1]for m in M]).replace(" ","")+"\n"
head+="def openingPowers2 : Fin 6→ℕ := !"+str([m[2]for m in M]).replace(" ","")+"\n"
head+="def scaleData : Fin 6→ℤ := !"+str(C).replace(" ","")+"\n"
tail="""
def tensorRead {R : Type*} [CommRing R] (g u : R) (p : List ZP) : R :=
  horner u (p.map (fun c=>IntegerPolyRootReplay.eval c g))

def carrier {R : Type*} [CommRing R] (g u : R) : R := tensorRead g u carrierData
def opening {R : Type*} [CommRing R] (i : Fin 6) (g u : R) : R := tensorRead g u (openingData i)
def diagonalRoot {R : Type*} [CommRing R] (i : Fin 6) (g : R) : R := IntegerPolyRootReplay.eval (diagonalData i) g
def boundary {R : Type*} [CommRing R] (i : Fin 6) (u : R) : R :=
  u^(openingPowers0 i)*(u-1)^(openingPowers1 i)*(u-2)^(openingPowers2 i)

def tensorCircuit (p : List ZP) : Circuit := nestedC .y (p.map Circuit.atom)
def boundaryCircuit (i : Fin 6) : Circuit :=
  powC .y (openingPowers0 i) ⊠ powC (.sub .y (intC 1)) (openingPowers1 i) ⊠
    powC (.sub .y (intC 2)) (openingPowers2 i)

def satLeft (i : Fin 6) : Circuit := intC (scaleData i) ⊠ tensorCircuit carrierData
def satRight (i : Fin 6) : Circuit :=
  boundaryCircuit i ⊠ tensorCircuit (openingData i) ⊞ (.atom (diagonalData i)) ⊠ tensorCircuit (quotientData i)

/-- Both sides have diagonal degree at most seven. The signed coefficient
bound and exact packed equality are checked over the integers. -/
theorem saturation_check (i : Fin 6) : check 8 (2^64) (satLeft i) (satRight i)=true := by
  fin_cases i <;> decide

theorem tensorCircuit_read {R : Type*} [CommRing R] (g u : R) (p : List ZP) :
    Kronecker.value g u (tensorCircuit p)=tensorRead g u p := by
  simp only [tensorCircuit,tensorRead,nestedC_value,List.map_map,Function.comp_def,Kronecker.value]

theorem boundaryCircuit_read {R : Type*} [CommRing R] (g u : R) (i : Fin 6) :
    Kronecker.value g u (boundaryCircuit i)=boundary i u := by
  simp only [boundaryCircuit,boundary,Kronecker.value,powC_value,intC_value,Int.cast_one,Int.cast_ofNat]

theorem saturation_identity {R : Type*} [CommRing R] [Nontrivial R] (i : Fin 6) (g u : R) :
    (scaleData i:R)*carrier g u=
      boundary i u*opening i g u+diagonalRoot i g*tensorRead g u (quotientData i) := by
  simpa only [satLeft,satRight,Kronecker.value,intC_value,tensorCircuit_read,boundaryCircuit_read,
    carrier,opening,diagonalRoot] using of_check g u (saturation_check i)

/-- The finite-candidate proof pays the diagonal factor. This local
cancellation assumes it explicitly. -/
theorem saturated_root {K : Type*} [Field K] (i : Fin 6) (g u : K)
    (diagonal : diagonalRoot i g=0) (D0 : carrier g u=0)
    (u0 : u≠0) (u1 : u-1≠0) (u2 : u-2≠0) : opening i g u=0 := by
  have e := saturation_identity i g u
  rw [D0,diagonal,mul_zero,zero_mul,add_zero] at e
  have live : boundary i u≠0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ u0) (pow_ne_zero _ u1)) (pow_ne_zero _ u2)
  exact (mul_eq_zero.mp e.symm).resolve_left live

end RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock.Split337
"""
target.write_text(head+tail,encoding="utf-8")
print(sha256:=__import__("hashlib").sha256(target.read_bytes()).hexdigest(), target.name)
