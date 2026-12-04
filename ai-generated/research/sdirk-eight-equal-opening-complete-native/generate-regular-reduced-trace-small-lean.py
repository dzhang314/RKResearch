"""Optional hybrid: keep J,S per-column, merge only bounded degree<=8 products."""
import argparse,json
from hashlib import sha256
from pathlib import Path

p=argparse.ArgumentParser(description=__doc__)
p.add_argument("receipt",type=Path)
p.add_argument("out",type=Path)
a=p.parse_args()
x=a.receipt.read_bytes()
assert sha256(x).hexdigest()=="7547fe4bc1212f915ea943f826e1977a423dd0e978c2b18737e1fd5c89d04ab0"
d=json.loads(x)
O=a.out
O.mkdir(exist_ok=True,parents=True)
B="SDIRK8RegularNegativeCompact"
P="SDIRK8RegularNegativeSmall"
N="RKCert.ReviewedNative."
ns="RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening"
opens="""open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker BivariateResidue NativePencilProjection
open RegularClock.FrontClock.Split337
"""
out=[]
def put(stem,imports,body):
    im="".join(f"public import {N}{j}\n"for j in dict.fromkeys(imports))
    f=O/(stem+".lean")
    f.write_text(f"module\n\n{im}\n@[expose] public section\nnamespace {ns}\n\n{opens}\n{body}\nend {ns}\n")
    out.append(f)
    return stem
const={"two","four","eight"}
dataname=lambda name:B+("ReducedConstants"if name in const else "Data"+name.capitalize())
def witness(k):
    w=d["witnesses"][k]
    return w["stride"],w["base"]
def packed(tag,l,r,o):
    m,b=witness(tag)
    return f"packedProduct {m} (2^{b}) regularNegMods {l} {r} {o} wit{tag}"
def boundedGate(k,l,r,c,imports):
    return put(P+"Gate"+k.capitalize(),imports,f"""set_option exponentiation.threshold 640 in
set_option maxRecDepth 8192 in
theorem small_checked_{k} : {packed(k,l,r,c)}=true := by
  decide
""")
pf={k:B+"ReducedConstants" for k in const}
pf["J"]="SDIRK8RegularNegativeColumnReadJ"
pf["S"]="SDIRK8RegularNegativeColumnReadS"
def ck(v):
    if v in const:return f"(read{v} u g)"
    if v in ("J","S"):return f"(columnRead{v} u g h)"
    return f"(smallRead{v} u g h)"
def readHead(k):
    return f"""theorem smallRead{k} {{R : Type*}} [Field R] (u g : R)
    (h : RootCondition regularNegMods u g) :
    Kronecker.value u g graph{k}=evaluate u g res{k}"""
# Put one gate and its semantic reading per cubic-coefficient input.
for k in [f"Q{i}" for i in range(4)]:
    G=boundedGate(k,"[[1]]",f"modSource{k}",f"res{k}",[dataname(k)])
    body=readHead(k)+f""" := by
  have e := read_packed_product h small_checked_{k}
  have one : evaluate u g [[1]]=1 := by
    simp only [evaluate,IntegerPolyRootReplay.eval,Int.cast_one,mul_zero,add_zero]
  have ch : ((17:ℤ):R)=0 := h.char
  rw [one,one_mul,modSource{k},modCoefficients_read u g traceColumn{k} ch] at e
  rw [graph{k},tensorCircuit_read,←eval_tensor_eq]
  exact e
"""
    pf[k]=put(P+"Read"+k,[G],body)
for node,op,l,r in d["dag"]:
    data=[dataname(k)for k in (node,l,r)]
    imp=[pf[l],pf[r],"SDIRK8RegularNegativeReducedTrace"]
    bind=f"(f:=graph{l}) (k:=graph{r}) (a:=res{l}) (b:=res{r}) (c:=res{node})"
    body="set_option maxRecDepth 8192 in\n"+readHead(node)+" :=\n"
    if op=="mul":
        assert len(d["residue"][l])+len(d["residue"][r])-2<=8
        G=boundedGate(node,"res"+l,"res"+r,"res"+node,data)
        stride,base=witness(node)
        body+=f"  read_mul_of_packed {bind}\n"
        body+=f"    (stride:={stride}) (base:=2^{base}) (w:=wit{node}) h\n"
        body+=f"    {ck(l)} {ck(r)} small_checked_{node}\n"
        imp=[G,*imp]
    else:
        bina,lemma=("plus","read_add_of")if op=="add" else ("minus","read_sub_of")
        body+=f"  {lemma} {bind} h {ck(l)} {ck(r)}\n"
        body+=f"    (by decide : regularNegMods.normal ({bina} res{l} res{r})=res{node})\n"
        imp=[data[0],*imp]
    pf[node]=put(P+"Read"+node.capitalize(),imp,body)
body=f"""theorem regular_negative_residue_inverse {{R : Type*}} [Field R] (u g : R)
    (h : RootCondition regularNegMods u g) :
    evaluate u g resinverse*Kronecker.value u g graphredtrace=1 := by
  have e := read_packed_product h checked_reduced_inverse_small_whole
  have one : evaluate u g [[1]]=1 := by
    simp only [evaluate,IntegerPolyRootReplay.eval,Int.cast_one,mul_zero,add_zero]
  rw [smallReadredtrace u g h]
  rwa [one] at e
"""
# Keep the same payment module name as the column alternative, never both.
put("SDIRK8RegularNegativeColumnReducedPayment",["SDIRK8RegularNegativeReducedSmallWholePilot",pf["redtrace"]],body)
manifest="".join(sha256(f.read_bytes()).hexdigest()+"  "+f.name+"\n"for f in out)
(O/"COMPILE-SMALL-ORDER").write_text(manifest)
print(len(out),"optional low-degree proof modules",sha256(manifest.encode()).hexdigest())
