#!/usr/bin/env python3
"""Export and replay both primitive SDIRK8 orbital arms.

Usage: export-primitive-centered-arms.py DATA.lean [--center {a,m}] [--json]
A output preserves both legacy a-arm byte streams. M output is generated data.
Do not use Python -O. Needs python-flint 0.9; no network or files are written.
"""
from argparse import ArgumentParser
import ast
import hashlib
import json
import math
from pathlib import Path
import re
import sys
from flint import ctx, fmpz_poly as Z

DATA = "c46942bad653539cbddce811cdb915b872ce21a8c6f3008b0ba99724c246365c"
A_PAIR = "5ddbdbc7b8f3f449e944c9c8a2f4f35b62faa25b38709a2b54bf6748afc3ecfa"
A_ARM = "00c4be803c5bce52e83b7d468b285fca68c60ca1980e6db2dc0c60851fcfa343"
A_LEAN = "8dde942f336898db7d054df1d8e73809a615c10966be98f3e73048f709cda080"
SQUARE = [["mul",0,0]]
PAIR = [["lin",0,2,"1","-1"],["lin",1,2,"1","-1"],["mul",3,4]]
TAIL = [["lin",0,1,"1","-1"],["mul",2,4],["mul",3,5]]
NS = "RKResearch.Certified.SDIRK8ACWordWitness.Primitive"

if not __debug__:
    raise RuntimeError("do not use Python -O")
ctx.threads = 1

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def js(obj):
    return (json.dumps(obj,sort_keys=True,separators=(",",":"))+"\n").encode("ascii")

def seed(text,name):
    m = re.search(r"^def "+name+r" : QP := fractions\s+(\d+)\s+(\[[^]]+\])",text,re.M)
    assert m
    return int(m[1]),Z(ast.literal_eval(m[2]))

def inputs(path):
    raw = Path(path).read_bytes()
    assert sha(raw)==DATA
    txt=raw.decode()
    P=Z(ast.literal_eval(re.search(r"^def P : ZP := (\[[^]]+\])",txt,re.M)[1]))
    assert P.degree()==28 and P[28]==1
    da,a = seed(txt,"aSeed")
    dm,m = seed(txt,"mSeed")
    D = math.lcm(13,da,dm)
    z = Z([0,D//13])
    return P,D,{ "a":2*(D//da)*a-z, "m":2*(D//dm)*m-z }

def split(p):
    k = math.gcd(*(int(c) for c in p)) or 1
    r = Z([int(c)//k for c in p])
    assert p==k*r
    return k,r

def norm(p):
    return sum(abs(int(x)) for x in p)

def pack(p,w):
    out=0
    for c in reversed(list(p)):
        out=(out<<w)+int(c)
    return out

def coeff(p,n):
    assert p.degree()<n
    return [str(int(p[i])) for i in range(n)]

def value(v):
    return [str(v[0]),coeff(v[1],28)]

def unpack(v):
    assert len(v[1])==28
    s,p=int(v[0]),Z(list(map(int,v[1])))
    assert s>0
    return s,p

def product(v):
    return v[0]*v[1]

def block(P,program,leaves,widths=()):
    """A single implementation of the old A and new M exact witness rows."""
    stack=list(leaves)
    widths=iter(widths)
    rows,observations=[],[]
    for op,i,j,*scalars in program:
        assert 0<=i<len(stack) and 0<=j<len(stack)
        (a,p),(b,q)=stack[i],stack[j]
        if op=="lin":
            u,v=map(int,scalars)
            g=math.gcd(u*a,v*b) or 1
            h,l=u*a//g,v*b//g
            k,r=split(h*p+l*q)
            out=g*k,r
            assert u*a==g*h and v*b==g*l and h*p+l*q==k*r
            assert product(out)==u*a*p+v*b*q
            check={"lin":list(map(str,(g,h,l,k)))}
            cost=abs(h)*norm(p)+abs(l)*norm(q)+k*norm(r)
            observations.append({"kind":"lin","cost_bits":cost.bit_length()})
        else:
            assert op=="mul" and not scalars
            quot,rem=divmod(p*q,P)
            k,r=split(rem)
            out=a*b*k,r
            cost=norm(p)*norm(q)+norm(P)*norm(quot)+k*norm(r)
            w=next(widths,None) or ((1+cost.bit_length()+63)//64)*64
            assert w>cost.bit_length() and cost<1<<w
            assert p*q==P*quot+k*r and quot.degree()<=26
            assert pack(p,w)*pack(q,w)-pack(k*r,w)==pack(P,w)*pack(quot,w)
            check={"mul":[w,str(k),coeff(quot,27)]}
            observations.append({"kind":"mul","cost_bits":cost.bit_length(),"width":w,
                "local_content_bits":k.bit_length(),"operand_bits":[norm(p).bit_length(),norm(q).bit_length()]})
        assert split(product(out))==out
        rows.append({"value":value(out),"check":check})
        stack.append(out)
    assert next(widths,None) is None
    return rows,observations,stack[-1]

def audit(P,envelope):
    """Replay serialized witnesses using the algebra, not producer objects."""
    env=list(map(unpack,envelope["leaves"]))
    assert len(envelope["program"])==len(envelope["rows"])
    for (op,i,j,*coefs),row in zip(envelope["program"],envelope["rows"],strict=True):
        assert 0<=i<len(env) and 0<=j<len(env)
        (a,p),(b,q)=env[i],env[j]
        s,r=unpack(row["value"])
        if op=="lin":
            u,v=map(int,coefs)
            g,h,l,k=map(int,row["check"]["lin"])
            assert (u*a,v*b,s)==(g*h,g*l,g*k)
            assert h*p+l*q==k*r
        else:
            assert op=="mul" and not coefs
            w,k,quotient=row["check"]["mul"]
            k,quot=int(k),Z(list(map(int,quotient)))
            assert len(quotient)==27 and s==a*b*k
            assert (p*q-k*r)==P*quot
            B=1<<w
            assert norm(p)*norm(q)+norm(P)*norm(quot)+norm(k*r)<B
            assert pack(p,w)*pack(q,w)-pack(k*r,w)==pack(P,w)*pack(quot,w)
            assert p*q%P==k*r
        env.append((s,r))
    return env

def make(P,D,t,label):
    base={"format":"scaled-residue-chain-1","source_packet_sha256":DATA,
          "selector":[str(int(c)) for c in P],"degree":28}
    z=Z([0,D//13])
    T=split(t)
    # Historical A uses scaled fixed square leaves; the M client reads the same
    # three fixedSquare definitions at scale 1 and never needs a padding lemma.
    fixed=[((D//13)**2,Z([26*j,-1])**2) for j in (1,4,7)]
    M=label=="m"
    fs=[(1,product(f)) for f in fixed] if M else fixed
    sq,sv,V=block(P,SQUARE,[T],() if M else (1152,))
    pa,pv,B=block(P,PAIR,[fs[0],fs[1],V],() if M else (1280,))
    tail,tv,H=block(P,TAIL,[fs[2],V,B,T])
    x1,x4,x7=(2*j*D-z for j in (1,4,7))
    assert product(V)==t**2%P
    assert product(B)==((x1**2-t**2)*(x4**2-t**2))%P
    assert product(H)==(t*(x1**2-t**2)*(x4**2-t**2)*(x7**2-t**2))%P
    sqp=base | dict(leaves=[value(T)],program=SQUARE,rows=sq,verified=sv)
    pp=base | dict(leaves=list(map(value,[fs[0],fs[1],V])),program=PAIR,rows=pa,verified=pv)
    tp=base | dict(leaves=list(map(value,[fs[2],V,B,T])),program=TAIL,rows=tail,verified=tv,chunks=[[0,2],[2,3]])
    if not M:
        hist_pair=pp | {
            "neg_control":{"row":2,"remainder_delta":["2^1280","-1"]},
            "verified":{"addition_cost_bits":[q["cost_bits"] for q in pv[:2]],
                "packing_width":pv[2]["width"],"product_cost_bits":pv[2]["cost_bits"]}}
        assert sha(js(hist_pair))==A_PAIR
        tp["prior_pair_json_sha256"]=A_PAIR
        payload=js(tp)
        assert sha(payload)==A_ARM
    else:
        C={"center":label,"square":sqp,"pair":pp,"tail":tp,
             "dependency_order":["square","pair","tail[0:2]","tail[2:3]"]}
        payload=js(C)
        C=json.loads(payload)
        sqp,pp,tp=(C[x] for x in ("square","pair","tail"))
    sqenv=audit(P,sqp);penv=audit(P,pp);tenv=audit(P,tp)
    assert sqenv[-1]==unpack(pp["leaves"][2])==unpack(tp["leaves"][1])
    assert penv[-1]==unpack(tp["leaves"][2]) and sqenv[0]==unpack(tp["leaves"][3])
    assert product(tenv[-1])==product(H)
    w,ki,_=tp["rows"][-1]["check"]["mul"]
    ki=int(ki)
    # Same packed point for a deliberately wrong remainder, rejected by norm.
    bad=H[1]+Z([1<<w,-1])
    assert pack(ki*bad,w)==pack(ki*H[1],w) and norm(ki*bad)>=1<<w
    assert bad!=H[1] and (bad-H[1]).degree()<P.degree()
    assert [o["cost_bits"] for o in [sv[0],pv[2],tv[1],tv[2]]]==(
        [1387,1445,1713,1956] if M else [1077,1238,1407,1502])
    return payload,T[0],sqp,pp,tp

def lean(label,centerScale,square,pair,tail):
    namespace=NS+label.upper()+"Arm"
    head=f"""module

public import RKCert.ReviewedNative.PackedScaledResidueChain

@[expose] public section

/-! Generated witnesses for the primitive centered-{label} arm. Do not track this file. -/
namespace {namespace}

open IntegerPolyRootReplay IntegerPolyRootReplay.ScaledResidueChain

"""
    def listZ(a):
        return "[\n  "+",\n  ".join(a)+"\n]"
    def row(name,r):
        s,ds=r["value"]
        v=f"def {name}Out : Value := ⟨{s}, {listZ(ds)}⟩\n\n"
        c=r["check"]
        if "lin" in c:
            args=" ".join("("+u+")" for u in c["lin"])
            return v+f"def {name}Witness : Witness := .lin {args}\n\n"
        w,k,q=c["mul"]
        return v+f"def {name}Witness : Witness := .mul {w} ({k}) {listZ(q)}\n\n"
    if label=="m":
        head+=f"def centerScale : Int := {centerScale}\n\n"
        head+=row("square",square["rows"][0])
        head+="".join(row(n,r) for n,r in zip(("left","right","pair"),pair["rows"],strict=True))
    body="".join(row(n,r) for n,r in zip(("difference","triple","arm"),tail["rows"],strict=True))
    out=(head+body+"end "+namespace+"\n").encode("utf-8")
    if label=="a":
        assert sha(out)==A_LEAN
    return out

def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("data",type=Path)
    parser.add_argument("--center",choices=("a","m"),default="m")
    parser.add_argument("--json",action="store_true")
    args=parser.parse_args()
    P,D,centers=inputs(args.data)
    p,s,v,g,h=make(P,D,centers[args.center],args.center)
    sys.stdout.buffer.write(p if args.json else lean(args.center,s,v,g,h))

if __name__=="__main__":
    main()
