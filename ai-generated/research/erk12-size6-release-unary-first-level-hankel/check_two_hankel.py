#!/usr/bin/env python3
"""Held ERK12 narrow unary-first-level rank test, not a suffix solve."""
import argparse
import ast
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path

BASE="ai-generated/research/"
FR="erk12-twenty-f9-r4-radau-eleven/profiles.py"
RC="erk12-size6-release-fixed-fold/receipt.json"
PIN={
    FR:"d5ccd2d94f75161bfcf4e0430e335f2e6eb42c89c4d67ae229a77f6d6ed69adb",
    RC:"d60acd30aa1b74824dc347da7148cef2eb1e9ba713874ff9c87bfd6f6e09eeb6",
    "erk12-size6-release-same-sign-split/README.md":"28f4e993f4755cc2e6acff2c970a5aa55f6b48db56f1b6619545ea882f97c368",
    "erk12-f9-offmesh-interleaved-repeat-twelve/README.md":"cd3eb15c1a0657a4d1cdbaf9604eb973f8a9a3d0416ccf83a27791e36721c9b3",
    "erk12-f9-offmesh-interleaved-repeat-twelve/physical.py":"5d5c30c2ae8337e0c6de56d09ca495fb4548d75d2157cffb8b57ba8143f6367e",
    "erk12-f9-offmesh-interleaved-repeat-twelve/front_check.py":"d0a4eae04e09c74a16ef22500d3902d917e53c5469e4788f606942c5437630c4",
    "erk12-size6-release-unary-seven/README.md":"2bec20f0a31c3722b487086a5bc83bdea5bef818499d786e47cf3b3d372ba19e",
    "erk12-ordinary20-fold13-profile-preserving-veto/README.md":"9140c60436c5d7be113ecae8ceb7aee33218db59c2d3a9548d2a9e67350dcda8",
    "erk12-twenty-fixed-fold-limits/README.md":"d50c887ba34e6de1dc3f7040ca6c86c405dbb86e40c51a012b91c5aafe169e91",
}
PREC=768
S=1<<PREC
COUNT={"add":0,"sub":0,"mul":0,"div":0,"meet":0}
PEAK=0


def need(b,msg):
    if not b:
        raise ArithmeticError(msg)


def bits(*a):
    global PEAK
    PEAK=max(PEAK,*[abs(x).bit_length() for x in a])
    need(PEAK<=4096,"integer register cap")


def op(k):
    COUNT[k]+=1
    need(sum(COUNT.values())<=384 and COUNT["div"]<=16,"dyadic operation cap")


def box(a,b):
    need(a<=b,"empty exact enclosure")
    bits(a,b)
    return a,b


Z=(0,0)
ONE=(S,S)
QUARTER=(S//4,S//4)
HALF=(S//2,S//2)


def read(x):
    need(isinstance(x,list) and len(x)==2 and
         all(isinstance(y,str) and len(y)<=276 for y in x),"archived endpoint shape")
    return box(*(int(y,16) for y in x))


def add(a,b):
    op("add")
    return box(a[0]+b[0],a[1]+b[1])


def sub(a,b):
    op("sub")
    return box(a[0]-b[1],a[1]-b[0])


def mul(a,b):
    op("mul")
    p=[x*y for x in a for y in b]
    bits(*p)
    return box(min(p)//S,-((-max(p))//S))


def unit(a):
    return a[1]<0 or 0<a[0]


def div(a,b):
    op("div")
    need(unit(b),"real denominator not separated")
    bits(a[0]*S,a[1]*S)
    p=[F(x*S,y) for x in a for y in b]
    lo,hi=min(p),max(p)
    return box(lo.numerator//lo.denominator,-((-hi.numerator)//hi.denominator))


def meet(a,b):
    op("meet")
    return box(max(a[0],b[0]),min(a[1],b[1]))


def enc(a):
    return [hex(x) for x in a]


def get(repo):
    data={}
    for path,h in PIN.items():
        p=repo/BASE/path
        need(0<p.stat().st_size<=65536,"pinned byte cap: "+path)
        x=p.read_bytes()
        need(sha256(x).hexdigest()==h,"source hash mismatch: "+path)
        data[path]=x
    return data


def front_witness(front_bytes):
    # Extract two literal assignments only; no code import/evaluation of profiles.py.
    fs=[g for g in ast.parse(front_bytes).body if isinstance(g,ast.FunctionDef) and g.name=="front"]
    need(len(fs)==1,"exact front definition")
    a,b=fs[0].body[:2]
    need(isinstance(a,ast.Assign) and isinstance(b,ast.Assign) and len(a.targets)==len(b.targets)==1
         and a.targets[0].id=="A" and b.targets[0].id=="b","literal assignment ingress")
    rows=ast.literal_eval(a.value.generators[0].iter)
    weights=ast.literal_eval(b.value.args[0].args[1].func.value)
    A=[list(map(F,x.split())) for x in rows]
    w=list(map(F,weights.split()))
    need(len(A)==len(w)==7 and [len(row) for row in A]==list(range(7)),"seven original rows")
    c=[sum(row,F(0)) for row in A]
    d=[sum((z*cj**2 for z,cj in zip(row,c)),F(0))-ci**3/3 for row,ci in zip(A,c)]
    v=[a*b for a,b in zip(w,d)]
    need(v==[0,0,F(-1,60),F(-1,120),F(1,36),F(1,45),F(-1,40)],"literal pure cubic marked reads")
    q2=sum(x*y**2 for x,y in zip(v,c))
    q3=sum(x*y**3 for x,y in zip(v,c))
    need(q2==0 and q3==F(1,3240),"two exact front moments")
    return {"b_C2_d3":str(q2),"b_C3_d3":str(q3),
            "unscaled_cross_moment":str(3*q3),"contact_low_mode_rank":2}


def ingress(receipt_bytes):
    z=json.loads(receipt_bytes)
    need(z["endpoint_format"]=="hex endpoints, scaled by 2^-768" and z["repeated_group"]==16,
         "archived encoding/repeat")
    q=z["projective_gate"]
    need(q["status"]=="NO_NONZERO_RELEASE" and q["chart_f"]==[1,0] and q["chart_e"]==[0,1]
         and len(q["branches"])==2 and
         all(r["delta_square_status"]=="NEGATIVE" for r in q["branches"]),
         "two actual old p rays, p = 1+u X")
    u=[read(r["u_enclosure"]) for r in q["branches"]]
    need(u[0][1]<u[1][0] or u[1][1]<u[0][0],"disjoint archived rays")
    groups=z["scalar_groups"]
    need([d["rep"] for d in groups]==[10,11,12,13,14,15,16,18,19],"actual fixed group ordering")
    cstar=read(groups[6]["clock"])
    data=[]
    for g in groups:
        d,mu,w=map(read,(g["clock"],g["weight"],g["nodal_derivative"]))
        K=mul(mul(d,sub(d,QUARTER)),sub(d,HALF))
        need(unit(mu) and unit(K) and unit(w),"pooled mass/contact/nodal guard")
        if g["rep"]==16:
            continue
        sep=sub(d,cstar)
        need(unit(sep),"singleton must differ from actual repeat")
        den=mul(mul(mu,K),mul(w,w))
        data.append((d,div(sep,den)))
    c_last=read(groups[-1]["clock"])
    need(unit(sub(ONE,c_last)),"q* last column nonzero")
    need(len(data)==8,"exact singleton count")
    return data,u


def determinant(m):
    a,b,c,d,e=m
    x=mul(mul(a,c),e)
    y=mul(mul(b,c),d)
    z=mul(a,mul(d,d))
    v=mul(e,mul(b,b))
    w=mul(c,mul(c,c))
    first=sub(sub(sub(add(add(x,y),y),z),v),w)
    second=add(sub(mul(a,sub(mul(c,e),mul(d,d))),
                   mul(b,sub(mul(b,e),mul(c,d)))),
               mul(c,sub(mul(b,d),mul(c,c))))
    return meet(first,second)


def test(data,u):
    m=[Z]*5
    for d,f in data:
        z=mul(f,add(ONE,mul(u,d)))
        for k in range(5):
            m[k]=add(m[k],z)
            if k<4:
                z=mul(z,d)
    a=determinant(m)
    return {"ray_u":enc(u),"hankel_moments":[enc(y) for y in m],
            "determinant":enc(a),"status":"EXCLUDED_BY_UNARY_FIRST_LEVEL" if unit(a) else "UNSEPARATED"}


def main():
    p=argparse.ArgumentParser()
    p.add_argument("--repo",type=Path,required=True)
    args=p.parse_args()
    data=get(args.repo)
    witness=front_witness(data[FR])
    clocks,u=ingress(data[RC])
    r=[test(clocks,z) for z in u]
    result=dict(scope="only fixed physical clocks and canonical donor, order-ten unary-first-level necessity",
                interpretation="a separated determinant excludes both contrast signs at its p ray; unseparated is no result",
                result_by_ray=r, exact_front=witness, caps={"counts":384,"divisions":16,"bits":4096},
                counters=COUNT,maximum_integer_bits=PEAK,endpoint_scale="2^-768",
                checker_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),inputs=PIN)
    out=json.dumps(result,sort_keys=True,separators=(",",":"))
    need(len(out)<=16384,"receipt cap")
    print(out)


if __name__=="__main__":
    main()
