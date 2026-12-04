"""Extract one raw-Q carry from the pinned cell data and published receipt."""
import ast
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys

REPO = Path(sys.argv[1]).resolve()
PARENT = "fdfc87e532ae06d62c6e721142662514f7fd5043"
RECEIPT = "95b589e0d1916051161e664ec30c72cb7690b161"
DATA = "ai-generated/lean/RKCert/ReviewedNative"
P = 1031
U = 559
BASE = 1 << 272
PINS = {
    "SDIRK8RegularCompleteCellTables": "7fdaf1780fa620496a9f370afad89ffd271c1455a15658c7c7c6d22e46ac757e",
    "SDIRK8MarkedCellCCNData": "ff105d4e5acbf567b1dbdcfa3d2944051c75a0895a8e0996b6e424ac6773c6eb",
    "SDIRK8MarkedCellCNData": "8ff38bb2618273eecaa1acbe206ae13c9c5583dc93acbc115dd8d9369d63e8b8",
    "SDIRK8MarkedCellCNCData": "9b31d5819f199f3a271f64d86103abe4a1341bbcd493af35879cb7a0c893c8b7",
    "SDIRK8MarkedCellCNNData": "42910a0d83aba9ad4ffbed49aa5e177cd61991beec610388550f42ffbaa5b29c",
    "SDIRK8MarkedCellNData": "53ccf7b8750d1f59789e427ad69a9c3d954048b735453b0203dac478b33dd251",
    "SDIRK8MarkedCellNCData": "949c77ccfee62bdbc736e20b1f4cf350c0aa334c5d6154086975634c32963ade",
    "SDIRK8MarkedCellNCCData": "608b2cbae24915145d5f331c2760ec9a55d9cfbd9421b1bfbe574790c89df40b",
    "SDIRK8MarkedCellNCNData": "b38688c47e68a70c2d133b58541e9579eac06d22265701b2c1182f3154f68c6a",
    "SDIRK8MarkedCellNNData": "c0b4ce0f8f198eb06f3b08234dfdb2274416916372b695816fa44e081b12b94f",
    "SDIRK8MarkedCellNNCData": "b0eb301edf390f42b789c08ef408577b03720722d7282eb33e119688bbe5e579",
    "SDIRK8MarkedCellNNNData": "596a454ab9226af3aff0e7c6a62ba2c185cdc80c1482285c79a190b8cb6b6b90",
    "SDIRK8RegularWordCellCData": "a71d43d63c8dbc38359b4e1a0a738e897a16d09f4172d73d7cbd96822cbcd63c",
    "SDIRK8RegularWordCellCCData": "8027218d4b7b61eafb134823c9696b5ea7644001ca9c05166046ca813892039d",
    "SDIRK8RegularWordCellCCCData": "e573ce15259402068ab8d99f06cd6fc2950bffa06ae3280bd189671f9c6a59bf",
    "SDIRK8RegularWordCellEmptyData": "a77b5a181cfb454f77802b30f604cff533a2bfc3a757fcc8218f359ea58e789f",
}


def blob(commit, path, pin):
    b = subprocess.check_output(["git", "-C", str(REPO), "show", f"{commit}:{path}"])
    assert sha256(b).hexdigest() == pin, path
    return b


# Lists carry exact integer coefficients, together with the syntactic
# l1 bound, so the Python check exercises the same bound as Packing.
def const(n):
    return [n], abs(n)


def add(a, b):
    p, A = a
    q, B = b
    out = [0]*max(len(p), len(q))
    for coeffs in (p, q):
        for i, x in enumerate(coeffs):
            out[i] += x
    return out, A+B


def neg(a):
    return [-x for x in a[0]], a[1]


def sub(a, b):
    return add(a, neg(b))


def mul(a, b):
    p, A = a
    q, B = b
    out = [0]*(len(p)+len(q)-1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            out[i+j] += x*y
    return out, A*B


def panel(t, data):
    out = data[-1]
    for a in data[-2::-1]:
        out = add(a, mul(t, out))
    return out


V = ([0, 1], 1)
data = {}
names = blob(PARENT, f"{DATA}/SDIRK8RegularCompleteCellTables.lean",
             PINS["SDIRK8RegularCompleteCellTables"]).decode()
for name, pin in PINS.items():
    if not name.endswith("Data"):
        continue
    text = blob(PARENT, f"{DATA}/{name}.lean", pin).decode()
    n = re.search(r"^def data(\w+) : Cell$", text, re.M)[1]
    values = {(int(j), int(i)): sum(ast.literal_eval(xs))
              for j, i, xs in re.findall(r"^  \| ([0-3]),([0-3])\s*=>\s*(\[.*\])$", text, re.M)}
    assert len(values) == 16 and n not in data
    data[n] = panel(V, [panel(const(U), [const(values[j, i]) for i in range(4)]) for j in range(4)])


def matrix(name):
    m = re.search(r"^def cells"+name+r"\s+: Fin 3→Fin 3→Cell := ([^\n]*\n[^\n]*\n[^\n]*)", names, re.M)
    x = [data[n] for n in re.findall(r"data([a-zA-Z]+)", m[1])]
    assert len(x) == 9
    a, b, c = [x[i:i+3] for i in (0, 3, 6)]
    return [a, [sub(x, y) for x, y in zip(c, b)], c]


def minor(p, i, j):
    return sub(mul(p[0][0], p[i][j]), mul(p[0][j], p[i][0]))


def polar(p, q, i, j):
    return sub(sub(add(mul(p[0][0], q[i][j]), mul(q[0][0], p[i][j])),
                   mul(p[0][j], q[i][0])), mul(q[0][j], p[i][0]))


def four(f):
    return [f(1, 1), neg(f(1, 2)), neg(f(2, 1)), f(2, 2)]


def det(a, b, c):
    return add(sub(mul(a[0], sub(mul(b[1], c[2]), mul(b[2], c[1]))),
                   mul(b[0], sub(mul(a[1], c[2]), mul(a[2], c[1])))),
               mul(c[0], sub(mul(a[1], b[2]), mul(a[2], b[1]))))


S, M, C = map(matrix, ("Strict", "Mass", "Clock"))
cols = list(zip(four(lambda i, j: minor(S, i, j)),
                four(lambda i, j: polar(M, S, i, j)),
                four(lambda i, j: polar(C, S, i, j))))
receipt = json.loads(blob(RECEIPT,
    "ai-generated/research/sdirk-eight-clean-opening-g1-exact-section/section.json",
    "2c251248ea34be91b9c6a19a13a2aa2f6ed568e96808b83922b3cedb47d2e641"))
assert (receipt["prime"], receipt["u"], receipt["g"]) == (P, U, 1)
D = U**3*(U-1)**2*(U-2)
guard_v = [0, 0, 0, -2, 5, -4, 1]
guard = mul(const(D), (guard_v, sum(map(abs, guard_v))))
carries = []
q_data = receipt["cofactors_V_coefficients"]
for i, q in enumerate(q_data):
    raw = mul(const((-1)**i*4096), det(*(c for j,c in enumerate(cols) if i != j)))
    product = mul(guard, (q, sum(map(abs, q))))
    e = sub(raw, product)[0]
    assert len(q) == 13 and len(e) == 19 and all(x % P == 0 for x in e)
    carry = [x//P for x in e]
    assert raw[1]+product[1]+P*sum(map(abs, carry)) < BASE
    carries.append(carry)
stamp = (json.dumps(carries, separators=(",", ":"))+"\n").encode()
assert sha256(stamp).hexdigest() == "2bf9079d6819d7b156573eeeb6bf2379dda0022a4827de9fe4ad19ccf5cb748c"

print("""module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveRawQResidue
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveSectionMap
public import RKCert.ReviewedNative.IntegerFixedFirstCircuit
import Mathlib.Tactic.Ring

@[expose] public section

/-! Finite check of the first raw cofactor only. The integer
carry disappears modulo 1031; the guard has not been canceled. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.G1RawFit
open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker Polynomial
open ArchiveQ0 ArchiveQ0.ExteriorPencil.ConstantColumns
""")
print(f"""def q0Coeffs : ZP := {q_data[0]}

def q0Carry : ZP :=
  {carries[0]}

def rawBase : ℕ := {BASE}

def guardExpr : Packing.Expr :=
  .coeff (559^3*558^2*557) (.atom {guard_v})
""")
print("""def actualQ0Expr : Packing.Expr :=
  fixedFirst 1 (archiveRawQCircuit 559 0)

def compareQ0Expr : Packing.Expr :=
  .plus (.times guardExpr (.atom q0Coeffs)) (.coeff 1031 (.atom q0Carry))

set_option maxRecDepth 2048 in
theorem raw_q0_check : Packing.equalCheck rawBase actualQ0Expr compareQ0Expr=true := by decide

theorem archive_raw_Q0_g1_fit :
    archivedRawClockCofactors (1:(ZMod 1031)[X]) 559 X 0=
      archiveSectionGuard (C (1:ZMod 1031)) (C (559:ZMod 1031)) X *
        IntegerPolyRootReplay.eval q0Coeffs (X:(ZMod 1031)[X]) := by
  let x : (ZMod 1031)[X] := X
  have checked := Packing.eq_of_packed x raw_q0_check
  have lhs : Packing.read x actualQ0Expr =
      archivedRawClockCofactors (1:(ZMod 1031)[X]) 559 x 0 := by
    simpa only [actualQ0Expr,fixedFirst_value,Int.cast_one,x] using
      (archive_raw_Q_circuit_g1_1031 (0:Fin 4)).symm
  have hguard : Packing.read x guardExpr =
      archiveSectionGuard (C (1:ZMod 1031)) (C (559:ZMod 1031)) x := by
    rw [C_1,C_ofNat]
    simp only [guardExpr,Packing.read,IntegerPolyRootReplay.eval,
      Int.cast_mul,Int.cast_pow,Int.cast_zero,Int.cast_ofNat,Int.cast_neg,
      mul_zero,add_zero,zero_add,archiveSectionGuard,rearGuard]
    ring
  have p0 : (1031:(ZMod 1031)[X])=0 := by
    calc
      _ = C (1031:ZMod 1031) := by rw [map_ofNat]
      _ = 0 := by rw [show (1031:ZMod 1031)=0 by decide,map_zero]
  have rhs : Packing.read x compareQ0Expr =
      archiveSectionGuard (C (1:ZMod 1031)) (C (559:ZMod 1031)) x *
        IntegerPolyRootReplay.eval q0Coeffs x := by
    change Packing.read x guardExpr * IntegerPolyRootReplay.eval q0Coeffs x +
      ((1031:ℤ): (ZMod 1031)[X])*IntegerPolyRootReplay.eval q0Carry x=_
    rw [hguard,Int.cast_ofNat,p0,zero_mul,add_zero]
  exact lhs.symm.trans (checked.trans rhs)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.G1RawFit""")
