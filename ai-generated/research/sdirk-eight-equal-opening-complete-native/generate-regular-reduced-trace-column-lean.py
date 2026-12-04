"""Verify the exact compact residue trace by independent g-coefficient identities."""
import argparse,json
from hashlib import sha256
from pathlib import Path
from itertools import chain

p=argparse.ArgumentParser(description=__doc__)
p.add_argument("receipt",type=Path)
p.add_argument("components",type=Path)
p.add_argument("out",type=Path)
p.add_argument("--columns-per-source",default=3,type=int)
a=p.parse_args(); O=a.out
v=a.receipt.read_bytes(); sv=a.components.read_bytes()
assert sha256(v).hexdigest()=="7547fe4bc1212f915ea943f826e1977a423dd0e978c2b18737e1fd5c89d04ab0"
assert sha256(sv).hexdigest()=="39bfb4aa817097188232707ab807068d66cad3397494c0b9aed7c9d197ad25bd"
D=json.loads(v); C=json.loads(sv)["parts"]
O.mkdir(exist_ok=True,parents=True)
B="SDIRK8RegularNegativeCompact"
P="SDIRK8RegularNegativeColumn"
N="RKCert.ReviewedNative."
ns="RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening"
base="BivariateIdealPackedColumns"
shell="open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker BivariateResidue NativePencilProjection\n"
shell+="open RegularClock.FrontClock.Split337\n"
leaf=list(C)
# Preserve the graph generator's explicit naming order, not JSON's sort order.
assert leaf==["J","Q0","Q1","Q2","Q3","S","T"]
leaf=["J","S","Q0","Q1","Q2","Q3"]
order=leaf
const={"two","four","eight"}
V=D["residue"].copy()
assert D["prime"]==17 and D["carrier"][-1]==[1] and len(D["modulus"])==285
V["inverse"]=D["inverse"];V["one"]=[[1]]
for l in leaf:V["input"+l]=[[x%17 for x in c]for c in C[l]["columns"]]
H=D["modulus"];M=D["carrier"];prime=D["prime"]
files=[]; plans=[]
dataname=lambda name:B+("ReducedConstants"if name in const else "Data"+name.capitalize())
def put(name,imports,body,uses_fincases=False):
    head="module\n\n"+"".join(f"public import {N}{i}\n"for i in dict.fromkeys(imports))
    extra="import Mathlib.Tactic.FinCases\n" if uses_fincases else ""
    f=O/(name+".lean")
    f.write_text(f"{head}{extra}\n@[expose] public section\nnamespace {ns}\n\n{shell}\n{body}\nend {ns}\n")
    files.append(f)
    return name
def term(k):
    if k=="one":return "[[1]]"
    if k.startswith("input"):return "modSource"+k[5:]
    return "res"+k
def z(T,n):
    return T[n] if 0<=n<len(T) else []
def norm(p):return sum(map(abs,p))
checked={}
def makeChecks(k,L,R,U,im):
    W=D["witnesses"][k]
    Q,S,F=W["w"]
    bound=lambda c:max(0,len(c)-1)
    degree=max(bound(V[L])+bound(V[R]),bound(V[U]),bound(Q),bound(M)+bound(S),bound(F))
    maxnorm=0
    for i in range(degree+1):
        r=sum(norm(z(V[L],j))*norm(z(V[R],i-j))for j in range(i+1))+norm(z(V[U],i))
        r+=norm(H)*norm(z(Q,i))+prime*norm(z(F,i))
        r+=sum(norm(z(M,j))*norm(z(S,i-j))for j in range(i+1))
        maxnorm=max(maxnorm,r)
    assert maxnorm<2**W["base"]
    var=f"idealCheckColumn (2^{W['base']}) regularNegMods {term(L)} {term(R)} {term(U)} wit{k}"
    tag=P+"Gate"+k.capitalize()
    names=[]
    proofname=lambda i:f"regular_{k}_col{i:02}"
    # Reuse the explicitly pinned J/14 pilot if it passes independent compilation.
    explicit={14:P.replace("NegativeColumn","NegativeCompactColumn")+"J14"}if k=="J"else {}
    if k=="inverse":
        explicit={4:"SDIRK8RegularNegativeReducedInversePilot"}
    taglist=[i for i in range(degree+1)if i not in explicit]
    for off in range(0,len(taglist),a.columns_per_source):
        group=taglist[off:off+a.columns_per_source]
        body="\n".join(f"set_option maxRecDepth 8192 in\ntheorem {proofname(i)} : {var} {i}=true := by\n  decide\n"
            for i in group)
        names.append(put(tag+f"At{group[0]:02}",[base,*im],body))
    for i,modname in explicit.items():
        # Alias only the proof name; the already paid coefficient is identical.
        prev="checkedJ_column14" if k=="J" else "checked_reduced_inverse_pilot"
        names.append(put(tag+"PilotAlias",[modname],
            f"theorem {proofname(i)} : {var} {i}=true := {prev}\n"))
    Cn=put(P+"Certificate"+k.capitalize(),names,
        f"theorem regular_{k}_columns (i : Fin {degree+1}) : {var} i.val=true := by\n  fin_cases i\n"
        +"".join(f"  · exact {proofname(i)}\n"for i in range(degree+1)),True)
    checked[k]=(Cn,degree)
    plans.append((k,degree,maxnorm))
    return Cn
def proofRoot(k,L,R,U):
    return (f"read_ideal_by_columns h (a:={term(L)}) (b:={term(R)}) (c:={term(U)})\n"
       f"    (w:=wit{k}) (base:=2^{D['witnesses'][k]['base']}) (n:={checked[k][1]})\n"
       f"    (by decide) (by decide) (by decide) (by decide) (by decide) regular_{k}_columns")
def readname(k):
    return "columnRead"+k
pf={k:B+"ReducedConstants"for k in const}
def oldread(k):
    return f"(read{k} u g)" if k in const else f"({readname(k)} u g h)"
for k in order:
    cert=makeChecks(k,"one","input"+k,k,[dataname(k)])
    body=f"""theorem {readname(k)} {{R : Type*}} [Field R] (u g : R)
    (h : RootCondition regularNegMods u g) :
    Kronecker.value u g graph{k}=evaluate u g res{k} := by
  have e := {proofRoot(k,"one","input"+k,k)}
  have one : evaluate u g [[1]]=1 := by
    simp only [evaluate,IntegerPolyRootReplay.eval,Int.cast_one,mul_zero,add_zero]
  have ch : ((17:ℤ):R)=0 := h.char
  rw [one,one_mul,modSource{k},modCoefficients_read u g traceColumn{k} ch] at e
  rw [graph{k},tensorCircuit_read,←eval_tensor_eq]
  exact e
"""
    pf[k]=put(P+"Read"+k,[cert],body)
for node,op,L,R in D["dag"]:
    den=[dataname(k) for k in [node,L,R]]
    premises=[pf[L],pf[R]]
    hdr=f"""theorem {readname(node)} {{R : Type*}} [Field R] (u g : R)
    (h : RootCondition regularNegMods u g) :
    Kronecker.value u g graph{node}=evaluate u g res{node}"""
    if op=="mul":
        cert=makeChecks(node,L,R,node,den)
        body=hdr+f""" := by
  have e := {proofRoot(node,L,R,node)}
  rw [graph{node},Kronecker.value,{oldread(L)},{oldread(R)}]
  exact e
"""
        pf[node]=put(P+"Read"+node.capitalize(),[cert,*premises],body)
    else:
        bina, lemma = ("plus","read_add_of")if op=="add"else ("minus","read_sub_of")
        body="set_option maxRecDepth 8192 in\n"+hdr+" :=\n"
        body+=f"  {lemma} {oldread(L)} {oldread(R)}\n"
        body+=f"    (by decide : regularNegMods.normal ({bina} res{L} res{R})=res{node})\n"
        pf[node]=put(P+"Read"+node.capitalize(),[den[0],*premises],body)
cert=makeChecks("inverse","inverse","redtrace","one",[dataname("inverse"),dataname("redtrace")])
body=f"""theorem regular_negative_residue_inverse {{R : Type*}} [Field R] (u g : R)
    (h : RootCondition regularNegMods u g) :
    evaluate u g resinverse*Kronecker.value u g graphredtrace=1 := by
  have e := {proofRoot("inverse","inverse","redtrace","one")}
  have one : evaluate u g [[1]]=1 := by
    simp only [evaluate,IntegerPolyRootReplay.eval,Int.cast_one,mul_zero,add_zero]
  rw [{readname("redtrace")} u g h]
  rwa [one] at e
"""
put(P+"ReducedPayment",[cert,pf["redtrace"]],body)
manifest="".join(sha256(f.read_bytes()).hexdigest()+"  "+f.name+"\n"for f in files)
(O/"COMPILE-COLUMN-ORDER").write_text(manifest)
print(len(files),"draft proof sources; columns",sum(n+1 for _,n,_ in plans),"manifest",sha256(manifest.encode()).hexdigest())
print("Max supports",sorted(plans,key=lambda p:p[1],reverse=True)[:5])
