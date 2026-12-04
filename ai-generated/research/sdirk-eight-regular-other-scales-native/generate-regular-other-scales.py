"""Verify the small E/O projection and emit its regular G inverse witness."""
import argparse,ast,json,re
from functools import reduce
from hashlib import sha256
from itertools import permutations
from pathlib import Path
from runpy import run_path
from flint import fmpz_poly as Z,nmod_poly

p=argparse.ArgumentParser(description=__doc__)
p.add_argument("source_checkout",type=Path,help="ai-generated directory")
p.add_argument("witness_code",type=Path)
p.add_argument("out",type=Path)
a=p.parse_args()
S=a.source_checkout
old=Path(__file__).with_name("bezout-resultant-columns.py")
basis=S/"research/sdirk-eight-depth-nine-equal-other-scales-impossible/certify.py"
parity=S/"lean/RKCert/ReviewedNative/SDIRK8EqualOpeningParityData.lean"
p1=sha256(basis.read_bytes()).hexdigest();p2=sha256(parity.read_bytes()).hexdigest()
assert p1=="bd7823781f68ced7e195854e7d21cfc95ada62bd8dff504eb7ee4129784e23ae"
assert p2=="6196e7b9ee96cd8b37c947eae7fdd9c69b969ed61e9286fbf541e7559dfacf68"
E,G,_=run_path(str(basis))["build"]();ctx=E.context()
helper=run_path(str(old))
mk=run_path(str(a.witness_code))
oi=ast.literal_eval(re.search(r"def oddData : List ZP := (.*)",parity.read_text()).group(1))
O=ctx.from_dict({(i,j):int(k) for j,c in enumerate(oi) for i,k in enumerate(c)if k})
serial=lambda fs:[list(map(int,z))for z in fs]
D={"E":serial(helper["columns"](E)),"G":serial(helper["columns"](G))}
R0=helper["univariate_in_u"](E.resultant(O,0))
X,Y=helper["cofactors"](E,O,R0)
W=reduce(lambda d,z:d.gcd(z),X+Y,R0)
X,Y=[helper["exact_quot"](t,W) for t in X],[helper["exact_quot"](t,W) for t in Y]
R=helper["exact_quot"](R0,W)
guard=Z([-1,1])**2*Z([-2,1])**2*Z([2,3,-12,4])
r=helper["exact_quot"](R,guard)
assert (R.degree(),r.degree())==(45,38) and r.content()==1
assert sum(bool(c)for p in X+Y for c in p)==391
assert helper["mpoly"](ctx,X)*E+helper["mpoly"](ctx,Y)*O==helper["mpoly"](ctx,[guard*r])
X,Y,O=serial(X),serial(Y),serial(helper["columns"](O))

prime=17
F=lambda p:nmod_poly([int(c)%prime for c in p],prime)
h=F(r)
assert h.degree()==38
scale=pow(int(h.leading_coefficient()),-1,prime)
H=h*scale
one,EL,_=F(D["E"][-1]).xgcd(H)
assert one.is_one()
Eall=[(EL*F(q))%H for q in D["E"]]
assert Eall[-1].is_one()
zeros=F([])
def reduce_outer(a):
    l=[c%H for c in a]
    while len(l)>5:
        c=l.pop()
        d=len(l)-5
        for j,k in enumerate(Eall[:-1]):l[d+j]=(l[d+j]-c*k)%H
    while l and not l[-1]:l.pop()
    return l
# Mult by G on the five-dimensional g-quotient. Take the first column
# of the adjugate and invert only its determinant, certified a unit mod H.
cols=[reduce_outer([zeros]*j+[F(c) for c in D["G"]]) for j in range(5)]
mat=[[cs[i] if i<len(cs) else zeros for cs in cols] for i in range(5)]
def det(M):
    N=len(M)
    r=zeros
    for perm in permutations(range(N)):
        signe=sum(x>y for j,x in enumerate(perm)for y in perm[j+1:])%2
        value=F([1])
        for i,j in enumerate(perm):value=(value*M[i][j])%H
        r += (-1)**signe*value
    return r%H
d,di,_=det(mat).xgcd(H)
assert d.is_one()
GI=[((-1)**j*di*det([[r[k]for k in range(5)if k!=j] for r in mat[1:]]))%H
    for j in range(5)]
w=mk["make_product_witness"](list(map(int,H)),serial(Eall),prime,D["G"],serial(GI),[[1]])
cap,norm=mk["bound"](list(map(int,H)),serial(Eall),prime,D["G"],serial(GI),[[1]],w)
assert cap<=85 and norm<2**160
bits=8*((norm.bit_length()+7)//8)

out=a.out
out.mkdir(exist_ok=True,parents=True)
N="RKCert.ReviewedNative."
ns="RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening"
prefix="""open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker
open RegularClock.KroneckerSource RegularClock.FrontClock.Split337 NativePencilProjection
"""
def put(stem,imports,body,last_imports="",opens=prefix):
    im="".join(f"public import {N}{d}\n" for d in imports)
    file=out/(stem+".lean")
    file.write_text(f"module\n\n{im}{last_imports}\n@[expose] public section\nnamespace {ns}\n\n{opens}\n{body}\nend {ns}\n")
    return file
J=lambda z:json.dumps(z,separators=(",",":"))
T=lambda a:"[\n  "+",\n  ".join(map(J,a))+"]"
C="SDIRK8RegularOtherScaleArithmetic"
results=[]
results.append(put(C,["SDIRK8RegularOpeningProjectionModels"],f"""def oddColumns : List ZP := {T(O)}

def oddEvenMultipliers : List ZP := {T(X)}
def oddOddMultipliers : List ZP := {T(Y)}
def oddScaleRootData : ZP := {J(list(map(int,r)))}
def oddScaleGuardData : ZP := {J(list(map(int,guard)))}

def oddScaleProjectionLeft : Circuit :=
  .add (.mul (tensorCircuit oddEvenMultipliers) (tensorCircuit evenColumns))
    (.mul (tensorCircuit oddOddMultipliers) (tensorCircuit oddColumns))

def oddScaleProjectionRight : Circuit := .mul (.atom oddScaleGuardData) (.atom oddScaleRootData)

set_option maxRecDepth 4096 in
theorem odd_columns_checked : check 16 (2^48) (tensorCircuit oddColumns)
    (swapCircuit (tensorCircuit oddData))=true := by
  decide

set_option maxRecDepth 4096 in
theorem odd_projection_checked : check 56 (2^144) oddScaleProjectionLeft oddScaleProjectionRight=true := by
  decide
"""))
Fibr="SDIRK8RegularOtherScaleResidueData"
prefs=prefix+"open BivariateResidue\n"
def packed(c):
    if len(c)<10:return J(c)
    bits=8*((max(abs(x).bit_length() for x in c)+8)//8)
    base,off=1<<bits,1<<(bits-1)
    m=sum((k+off)<<(bits*i) for i,k in enumerate(c))
    assert [((m>>(bits*i))&(base-1))-off for i in range(len(c))]==c
    return f"unpackResidue {base} {off} {len(c)} 0x{m:x}"
TP=lambda v:"[\n  "+",\n  ".join(map(packed,v))+"]"
results.append(put(Fibr,[C,"SDIRK8NegativeWholeResidueData"],f"""def oddScaleModulus : ZP := {J(list(map(int,H)))}
def oddScaleCarrier : Tensor := {TP(serial(Eall))}
def oddScaleLeadInverse : ZP := {J(list(map(int,EL)))}
def oddScaleGInverse : Tensor := {TP(serial(GI))}
def oddScaleFibre : FibreInverseData := ⟨oddScaleModulus,38,oddScaleLeadInverse,oddScaleCarrier,oddScaleGInverse⟩
def oddScaleModuli : Moduli := ⟨17,oddScaleModulus,38,oddScaleCarrier,5⟩
def oddScaleRootScale : ℤ := {scale}
def oddScaleInverseWitness : IdealWitness := ⟨{TP(w[0])},{TP(w[1])},{TP(w[2])}⟩
""",opens=prefs))
Gate="SDIRK8RegularOtherScaleResidueGates"
results.append(put(Gate,[Fibr],f"""set_option maxRecDepth 4096 in
theorem odd_scale_modulus_check :
    SmallResidue.reduceCoeffs 17 (IntegerPolyRootReplay.scale oddScaleRootScale oddScaleRootData)=oddScaleModulus := by
  decide

set_option maxRecDepth 4096 in
theorem odd_scale_leading_check : oddScaleFibre.leadCheck 17 (evenColumns.getD 5 [])=true := by
  decide

set_option maxRecDepth 4096 in
theorem odd_scale_carrier_check : oddScaleFibre.carrierCheck 17 evenColumns=true := by
  decide

set_option maxRecDepth 4096 in
theorem odd_scale_G_inverse_check :
    packedProduct {cap+1} (2^{bits}) oddScaleModuli oddScaleGInverse discriminantColumns
      [[1]] oddScaleInverseWitness=true := by
  decide
""",opens=prefs))
rec=dict(inputs=[p1,p2],pr=17,E=D["E"],O=O,G=D["G"],co_E=X,co_O=Y,axis=list(map(int,r)),
    guard=list(map(int,guard)),full=list(map(int,R)),modulus=list(map(int,H)),
    leadInverse=list(map(int,EL)),monic=serial(Eall),inverse=serial(GI),w=w)
serial_bytes=(json.dumps(rec,sort_keys=True,separators=(",",":"))+"\n").encode()
(out/"exact-other-scale.json").write_bytes(serial_bytes)
print("Exact EO degree45 from 391 coefficients; guarded degree38. Whole p=17 G inverse gate",
      cap+1,bits,len(serial_bytes),sha256(serial_bytes).hexdigest())
for f in results:print(sha256(f.read_bytes()).hexdigest(),f.name, f.stat().st_size)
