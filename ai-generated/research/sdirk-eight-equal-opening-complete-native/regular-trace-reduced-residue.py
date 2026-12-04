"""Check the simplified coincident-clock trace inverse over the full degree-284 residue at p=17."""
import argparse
from hashlib import sha256
from itertools import permutations
import json
from pathlib import Path
from runpy import run_path
from flint import fmpz_poly,nmod_poly

p=argparse.ArgumentParser(description=__doc__)
p.add_argument("cofactor_record",type=Path)
p.add_argument("component_record",type=Path)
p.add_argument("witness_code",type=Path)
p.add_argument("out",type=Path)
a=p.parse_args()
primary=a.cofactor_record.read_bytes()
secondary=a.component_record.read_bytes()
pin1=sha256(primary).hexdigest()
pin2=sha256(secondary).hexdigest()
assert pin1=="5a2130a3dcca0072a893e8a875059ba17c5cb9c6543de6071452d701993545c9"
assert pin2=="39bfb4aa817097188232707ab807068d66cad3397494c0b9aed7c9d197ad25bd"
D=json.loads(primary)
C=json.loads(secondary)["parts"]
make=run_path(str(a.witness_code))
prime=17
Z=lambda c:nmod_poly([int(x)%prime for x in c],prime)
fg=Z(D["deflated_R"])
assert fg.degree()==284
lc=int(fg.leading_coefficient())
lci=pow(lc,-1,prime)
H=fg*lci
e=list(map(Z,D["E"]))
assert len(e)==6
one,ilc,_=e[-1].xgcd(H)
assert one.is_one()
M=[(c*ilc)%H for c in e]
assert M[-1].is_one()
zeros=Z([])
ones=Z([1])

def trim(x):
    while x and not x[-1]:x.pop()
    return x

def reduce(f):
    f=[x%H for x in f]
    while len(f)>5:
        c=f.pop()
        i=len(f)-5
        if c:
            for j,t in enumerate(M[:-1]):
                f[i+j]=(f[i+j]-c*t)%H
    return trim(f)

def op(tag,a,b):
    if tag=="mul":
        out=[zeros]*max(0,len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                out[i+j]+=x*y
    elif tag in ('add','sub'):
        out=[zeros]*max(len(a),len(b))
        for i,x in enumerate(a):out[i]+=x
        for i,x in enumerate(b): 
            if tag=='add':out[i]+=x
            else:out[i]-=x
    else:
        raise ValueError(tag)
    return reduce(out)

def zs(v):
    return list(map(int,v))
def zd(vv):
    return [zs(a) for a in vv]
Z0=zd([ones])

coeffs={**{k:d["columns"] for k,d in C.items() if k!="T"},
        "two":[[2]],"four":[[4]],"eight":[[8]]}
polys={k:reduce(list(map(Z,v))) for k,v in coeffs.items()}
nodes=[]
def put(n,k,a,b):
    polys[n]=op(k,polys[a],polys[b]);nodes.append([n,k,a,b])
put("J2","mul","J","J");put("J3","mul","J2","J")
put("JS","mul","two","J");put("sigma","sub","S","JS")
put("sigma2","mul","sigma","sigma");put("sigma3","mul","sigma2","sigma")
put("Q0J3","mul","Q0","J3");put("red0","mul","eight","Q0J3")
put("Q1sigma","mul","Q1","sigma");put("r1","mul","Q1sigma","J2")
put("red1","mul","four","r1")
put("red2s","mul","Q2","sigma2");put("red2Tail","mul","red2s","J")
put("red2","mul","two","red2Tail");put("red3","mul","Q3","sigma3")
put("redsum01","add","red0","red1");put("redsum012","add","redsum01","red2")
put("redtrace","add","redsum012","red3")
assert len(nodes)==18
# Invert multiplication by the simplified trace on the degree-five carrier
# algebra using the classical adjugate. This avoids the E/N projection.
basis=[[zeros]*j+[ones] for j in range(5)]
cols=[op("mul",polys["redtrace"],h) for h in basis]
mat=[[cs[i] if i<len(cs) else zeros for cs in cols] for i in range(5)]
def det(A):
    k=len(A);r=zeros
    for perm in permutations(range(k)):
        flip=sum(x>y for j,x in enumerate(perm)for y in perm[j+1:])%2
        v=ones
        for i,j in enumerate(perm):v=(v*A[i][j])%H
        r+=(-1)**flip*v
    return r%H
unit,inv_det,_=det(mat).xgcd(H)
assert unit.is_one()
inv=[((-1)**j*inv_det*det([[r[k]for k in range(5)if k!=j] for r in mat[1:]]))%H
     for j in range(5)]
assert op("mul",polys["redtrace"],inv)==[ones]
witnesses={}
stats=[]
def witness(tag,X,Y,U):
    H0,M0=zs(H),zd(M)
    L=make["make_product_witness"](H0,M0,prime,X,Y,U)
    G,N=make["bound"](H0,M0,prime,X,Y,U,L)
    stride=G+1;base=((N.bit_length()+7)//8)*8
    assert G <= 566 and N < 2**112
    witnesses[tag]=dict(w=L,stride=stride,base=base)
    stats.append((sum(len(v)for F in L for v in F),tag,stride,base))
for k,v in coeffs.items():
    if k not in ("two","four","eight"):
        witness(k,Z0, [[x%prime for x in c] for c in v], zd(polys[k]))
for name,tag,l,r in nodes:
    if tag=="mul":
        witness(name,zd(polys[l]),zd(polys[r]),zd(polys[name]))
witness("inverse",zd(polys["redtrace"]),zd(inv),Z0)

rec=dict(source=pin1,component=pin2,prime=prime,modulus=zs(H),leading_unit=lc,
    leading_scale=lci,carrier=zd(M),evenLeadingInverse=zs(ilc),inverse=zd(inv),
    dag=nodes,residue={k:zd(v)for k,v in sorted(polys.items())},witnesses=witnesses)
raw=(json.dumps(rec,separators=(",",":"),sort_keys=True)+"\n").encode()
a.out.write_bytes(raw)
print("Whole degree-284 p=17; exact unit inverse, 18 arithmetic nodes from six literal tensor inputs;",
      len(witnesses),"multiplication and leaf gates. Record",len(raw),"bytes",sha256(raw).hexdigest())
print("Worst witnesses (signed words, label, stride, log2 base):",sorted(stats,reverse=True)[:5])
