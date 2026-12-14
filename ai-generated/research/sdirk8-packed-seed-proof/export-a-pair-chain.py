#!/usr/bin/env python3
"""Generate and audit the real three-node primitive Ga-pair chain as Lean source or exact JSON."""
import ast, hashlib, json, math, re, sys
from pathlib import Path
from flint import fmpz_poly as Z

if not __debug__:
    raise RuntimeError("do not use Python -O")
if len(sys.argv) not in (2, 3) or (len(sys.argv) == 3 and sys.argv[2] != "--json"):
    raise SystemExit("usage: export-a-pair-chain.py DATA.lean [--json]")
raw = Path(sys.argv[1]).read_bytes()
pin = "c46942bad653539cbddce811cdb915b872ce21a8c6f3008b0ba99724c246365c"
assert hashlib.sha256(raw).hexdigest()==pin
s = raw.decode()

def seed(n):
    m = re.search(r"^def "+n+r" : QP := fractions\s+(\d+)\s+(\[[^]]+\])",s,re.M)
    return int(m[1]),Z(ast.literal_eval(m[2]))

P = Z(ast.literal_eval(re.search(r"^def P : ZP := (\[[^]]+\])",s,re.M)[1]))
assert P.degree()==28 and P[28]==1
da,a = seed("aSeed")
dm,_ = seed("mSeed")
D = math.lcm(13,da,dm)
z = Z([0,D//13])
ta = 2*(D//da)*a-z
cg = lambda p: math.gcd(*(int(x) for x in p)) or 1
norm = lambda p: sum(abs(int(x)) for x in p)
prim = lambda p,g: Z([int(c)//g for c in p])
scalar = lambda n: str(int(n))
coeff = lambda p,n: [scalar(p[i]) for i in range(n)]
ga = cg(ta)
ra = prim(ta,ga)**2%P
ka = cg(ra)
va = (ga**2*ka,prim(ra,ka))
fixed = [((D//13)**2,Z([26*j,-1])**2) for j in (1,4)]
leaves = fixed+[va]
stack = list(leaves)
program = [
    ["lin",0,2,"1","-1"],
    ["lin",1,2,"1","-1"],
    ["mul",3,4],
]
data = []
linear_costs = []

def entry(v):
    return [scalar(v[0]),coeff(v[1],28)]

for op,i,j,*scalars in program:
    assert 0<=i<len(stack) and 0<=j<len(stack)
    (a,p),(b,q) = stack[i],stack[j]
    if op=="lin":
        u,v = map(int,scalars)
        g = math.gcd(a*u,b*v)
        aa,bb = a*u//g,b*v//g
        r = aa*p+bb*q
        k = cg(r)
        assert r==k*prim(r,k) and g*aa==a*u and g*bb==b*v
        out = g*k,prim(r,k)
        linear_costs.append((abs(aa)*norm(p)+abs(bb)*norm(q)+k*norm(out[1])).bit_length())
        d = {"lin":list(map(scalar,(g,aa,bb,k)))}
    else:
        quotient,r = divmod(p*q,P)
        k = cg(r)
        out = a*b*k,prim(r,k)
        cost = norm(p)*norm(q)+k*norm(out[1])+norm(P)*norm(quotient)
        w = 1280
        B = 1<<w
        assert cost.bit_length()==1238 and cost<B
        def pack(p):
            x = 0
            for c in reversed(list(p)):
                x = B*x+int(c)
            return x
        assert p*q==P*quotient+k*out[1]
        assert pack(p)*pack(q)-pack(k*out[1])==pack(P)*pack(quotient)
        bad = out[1]+Z([B,-1])
        assert pack(k*bad)==pack(k*out[1])
        assert norm(p)*norm(q)+k*norm(bad)+norm(P)*norm(quotient)>=B
        assert (p*q-k*bad)%P==Z([-k*B,k])
        d = {"mul":[w,scalar(k),coeff(quotient,27)]}
    data.append({"value":entry(out),"check":d})
    stack.append(out)
s,r = stack[-1]
x0,x1 = (2*j*D-z for j in (1,4))
assert s*r==((x0*x0-ta*ta)*(x1*x1-ta*ta))%P
raw = (json.dumps({"format":"scaled-residue-chain-1",
                  "source_packet_sha256":pin,
                  "selector":[str(int(c)) for c in P],
                  "degree":28,
                  "leaves":[entry(v) for v in leaves],
                  "program":program,
                  "rows":data,
                  "neg_control":{"row":2,"remainder_delta":["2^1280","-1"]},
                  "verified":{"addition_cost_bits":linear_costs,"packing_width":w,
                              "product_cost_bits":cost.bit_length()}},sort_keys=True,
                 separators=(",",":")) + "\n").encode("ascii")

if len(sys.argv) == 3:
    sys.stdout.buffer.write(raw)
    raise SystemExit(0)

pin = "5ddbdbc7b8f3f449e944c9c8a2f4f35b62faa25b38709a2b54bf6748afc3ecfa"
assert len(raw) == 33323 and hashlib.sha256(raw).hexdigest() == pin
p = json.loads(raw)
assert p["format"] == "scaled-residue-chain-1" and p["degree"] == 28
assert p["program"] == [["lin",0,2,"1","-1"],["lin",1,2,"1","-1"],["mul",3,4]]
a, b, c = p["rows"]

def integer(d):
    assert type(d) is str and re.fullmatch(r"0|-?[1-9][0-9]*",d)
    return d

def coeffs(ds, n):
    assert len(ds)==n
    return "[\n  "+",\n  ".join(map(integer,ds))+"\n]"

def value(name, row):
    scale, ds = row["value"]
    return f"def {name} : Value := ⟨{integer(scale)}, {coeffs(ds,28)}⟩\n\n"

def lin(name, row):
    assert set(row["check"]) == {"lin"} and len(row["check"]["lin"])==4
    args = " ".join("("+integer(d)+")" for d in row["check"]["lin"])
    return f"def {name} : Witness := .lin {args}\n\n"

assert set(c["check"])=={"mul"}
w,k,q=c["check"]["mul"]
assert w==1280
head=f"""module

public import RKCert.ReviewedNative.PackedScaledResidueChain

@[expose] public section

/-! Generated from {pin}. Do not track this file. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness.PrimitiveAPairChain

open IntegerPolyRootReplay IntegerPolyRootReplay.ScaledResidueChain

"""
end="end RKResearch.Certified.SDIRK8ACWordWitness.PrimitiveAPairChain\n"
print(head+value("leftOut",a)+lin("leftWitness",a)+
      value("rightOut",b)+lin("rightWitness",b)+value("pairOut",c)+
      f"def productContent : Int := {integer(k)}\n\n"+
      f"def productQuotient : ZP := {coeffs(q,27)}\n\n"+end,end="")
