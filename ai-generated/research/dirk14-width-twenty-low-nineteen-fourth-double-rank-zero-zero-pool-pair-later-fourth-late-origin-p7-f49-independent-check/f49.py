#!/usr/bin/env python3
"""Independent bounded standard-library F49 check, no role enumeration."""

import json
from hashlib import sha256
from os import environ, pathsep
from pathlib import Path, PurePosixPath
from sys import argv

P = 7
MAX_DEGREE = 8
PREFIX = "dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-"
INPUTS = (
    (PREFIX + "later-fourth-late-origin-p7-stage-a", "5fcd5fd02b7df3df8c4b3f27eed8453309ab1fa4f397485c46e159c04e479799"),
    (PREFIX + "later-fourth-late-origin-p7-f49-collision-exclusion", "6f7ff56e59e17d8d2de2b4de59a8f6a088ddc5c6985fca13551d4d129e5a543e"),
    (PREFIX + "later-fourth-late-origin-p7-f49-complete", "16b2f44138f7b512420d99038a8cb3c258d1eb0d8be5a572167525d6c7bfc0de"),
)
RECEIPT_PACKET = INPUTS[0][0]
RECEIPTS = (
    (RECEIPT_PACKET, "REPLAY_OBSERVED.sha256", "a8be7f0702b6270d404681bb170ee92d65ff78c22c0b23564d4cf15aff62927d"),
    (RECEIPT_PACKET, "first3.stdout", "436ced5d8224e14fce2f70d7d0bcde044c2f5d391a525f99f5ea3af3691f839f"),
    (RECEIPT_PACKET, "first3.stderr", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"),
)
Z, O, u = (0,0), (1,0), (0,1)


def need(condition, name, detail=None):
    if not condition:
        raise ValueError((name,detail))


def sha(x):
    return sha256(x).hexdigest()


def emit(name, obj):
    print(name+" "+json.dumps(obj,sort_keys=True,separators=(",",":")),flush=True)


def manifest_payloads(folder, data):
    lines = data.decode("ascii").splitlines()
    need(1 <= len(lines) <= 12, "bounded manifest", folder.name)
    found = set()
    for line in lines:
        want, rel = line.split(maxsplit=1)
        rel = rel.removeprefix("*")
        p = PurePosixPath(rel)
        need(p.parts and not p.is_absolute() and ".." not in p.parts
             and len(want)==64 and rel not in found, "exact relative manifest row", rel)
        need(sha((folder/rel).read_bytes())==want, "exact payload", (folder.name,rel))
        found.add(rel)
    return len(lines)


def verify_inputs():
    here = Path(__file__).resolve().parent
    nrows = "packet\tmanifest_sha256\n"+"".join(n+"\t"+h+"\n" for n,h in INPUTS)
    rrows = "packet\tartifact\tsha256\n"+"".join(n+"\t"+a+"\t"+h+"\n" for n,a,h in RECEIPTS)
    need((here/"PINNED.tsv").read_bytes()==nrows.encode("ascii"), "exact mathematical pin bytes")
    need((here/"RECEIPT-PINS.tsv").read_bytes()==rrows.encode("ascii"), "exact observed pin bytes")
    roots = environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep)
    need(all(roots) and 1 <= len(roots) <= 4, "bounded exact input roots")
    found = {}
    rows = []
    for packet,h in INPUTS:
        for root in roots:
            folder = Path(root).resolve()/packet
            f = folder/"SHA256SUMS"
            if f.is_file():
                data = f.read_bytes()
                if sha(data)==h:
                    rows.append({"packet":packet,"manifest":h,"payloads":manifest_payloads(folder,data)})
                    found[packet] = folder
                    break
        need(packet in found, "missing exact mathematical parent", packet)
    payloads = {}
    for packet,artifact,h in RECEIPTS:
        data = (found[packet]/artifact).read_bytes()
        need(sha(data)==h, "exact Stage A observed artifact", artifact)
        payloads[artifact] = data
    manifest_payloads(found[RECEIPT_PACKET],payloads["REPLAY_OBSERVED.sha256"])
    need(not payloads["first3.stderr"], "Stage A empty stderr")
    logs = payloads["first3.stdout"].decode("ascii").splitlines()
    factors = [json.loads(line[7:]) for line in logs if line.startswith("factor ")]
    kept = [f for f in factors if not f["proved_unit_guard_hits"]]
    need([(f["coefficients_ascending"],f["multiplicity"]) for f in factors]
         == [([0,1],8),([1,1],14),([5,1],3),([6,1],3),([3,2,1],1)],
         "complete Stage A factor power ledger")
    need(len(kept)==1 and kept[0]["degree"]==2 and kept[0]["coefficients_ascending"]==[3,2,1]
         and kept[0]["frobenius_proper_checks"]==[1], "unique F49 ingress")
    ledger, = [json.loads(line[14:]) for line in logs if line.startswith("ground ledger ")]
    need(ledger["full_degree"]==30 and ledger["retained_mass"]==2
         and ledger["retained_degree_multiplicity"]==[[2,1]]
         and ledger["verified_product"] and ledger["all_irreducibilities_checked"],
         "verified Stage A ledger")
    emit("pins",rows)
    emit("ground ingress",{"coefficients_ascending":[3,2,1],"degree":2,
                           "retained_mass":2,"receipt_sha256":sha(payloads["first3.stdout"])})


def f(a,b=0):
    return (a%P,b%P)


def add(x,y):
    return f(x[0]+y[0],x[1]+y[1])


def neg(x):
    return f(-x[0],-x[1])


def sub(x,y):
    return add(x,neg(y))


def mul(x,y):
    a,b=x
    c,d=y
    return f(a*c+4*b*d,a*d+b*c+5*b*d)


def S(n,x):
    return mul(f(n),x)


def inv(x):
    a,b=x
    norm=(a*a+5*a*b+3*b*b)%P
    need(norm!=0,"F49 nonzero pivot",x)
    y=S(pow(norm,-1,P),f(a+5*b,-b))
    need(mul(x,y)==O,"checked inverse",x)
    return y


def quot(x,y):
    return mul(x,inv(y))


def trim(p):
    q=list(p)
    while q and q[-1]==Z:
        q.pop()
    need(len(q) <= MAX_DEGREE+1,"bounded polynomial degree",len(q)-1)
    return tuple(q)


def pa(a,b):
    return trim(add(a[i] if i<len(a) else Z,b[i] if i<len(b) else Z)
                for i in range(max(len(a),len(b))))


def ps(a,b):
    return pa(a,tuple(neg(x) for x in b))


def sc(a,x):
    return trim(mul(c,x) for c in a)


def pm(a,b):
    if not a or not b:
        return ()
    need(len(a)+len(b)-2 <= MAX_DEGREE,"bounded polynomial multiplication")
    out=[Z]*(len(a)+len(b)-1)
    for i,ai in enumerate(a):
        for j,bj in enumerate(b):
            out[i+j]=add(out[i+j],mul(ai,bj))
    return trim(out)


def cube(a):
    return pm(pm(a,a),a)


def at(a,x):
    r=Z
    for c in reversed(a):
        r=add(c,mul(r,x))
    return r


def dv(a,b):
    need(bool(b),"zero polynomial divider")
    r=a
    h=[Z]*max(0,len(a)-len(b)+1)
    while r and len(r)>=len(b):
        d=len(r)-len(b)
        v=quot(r[-1],b[-1])
        h[d]=v
        new=ps(r,(Z,)*d+sc(b,v))
        need(len(new)<len(r),"strict Euclidean degree descent")
        r=new
    H=trim(h)
    need(pa(pm(H,b),r)==a,"exact Euclidean multiplication-back")
    return H,r


def mon(a):
    return sc(a,inv(a[-1])) if a else ()


def gcd(a,b):
    for _ in range(MAX_DEGREE+2):
        if not b:
            return mon(a)
        _,r=dv(a,b)
        a,b=b,r
    raise ValueError("Euclidean cap")


def main():
    need(len(argv)==1,"no command line arguments")
    verify_inputs()
    need((2*2-4*3)%P == 6 and 6 not in {i*i%P for i in (1,2,3)},
         "quadratic nonsquare discriminant")
    need(mul(u,u)==f(4,5),"quadratic representation")
    D=sub(S(6,u),O)
    u2=mul(u,u)
    u3=mul(u,u2)
    d2=mul(D,D)
    ud=mul(u,D)
    u2d=mul(u2,D)
    r2=trim((add(add(mul(d2,sub(O,u)),ud),u2),S(-4,add(d2,ud)),S(6,d2)))
    r1=trim((neg(add(add(mul(u,d2),ud),u2)),S(4,add(mul(u,d2),ud)),Z,S(-4,d2)))
    r0=trim((add(u2d,u3),S(-4,u2d),Z,Z,d2))
    F=ps(sc(r2,S(9,u2)),sc(r1,add(sub(S(27,u2),S(12,u)),O)))
    G=ps(sc(r0,S(9,sub(S(4,u),O))),sc(r1,sub(O,S(3,u))))
    need(mon(F)==(f(1,3),f(6,6),f(5,3),O) and mon(G)==(f(6),f(3),Z,f(1,5),O),
         "independent construction of both k operands")
    g=gcd(F,G)
    need(len(g)==2 and g[-1]==O,"one monic linear secondary gcd",g)
    k=neg(g[0])
    need(k==f(1,2) and at(F,k)==Z and at(G,k)==Z,"unique actual F49 k",k)
    s=inv(k)
    P2=mul(u,mul(s,s))
    tau=quot(u,D)
    t=mul(s,tau)
    c1=mul(S(9,u2),sub(S(4,u),O))
    lam=quot(c1,S(12,at(r1,k)))
    W=pm((P2,neg(s),O),(neg(t),O))
    W0=W[0]
    den=S(5,sub(S(9,u),f(2)))
    alpha=quot(mul(s,u),den)
    kappa=quot(S(-6,sub(O,S(4,u))),den)
    a0=sub(alpha,t)
    mu0=mul(lam,a0)
    theta=sub(inv(f(5)),quot(kappa,f(4)))
    U=(neg(quot(lam,W0)),sub(inv(f(4)),lam))
    V=pa((Z,Z,theta),pm((a0,kappa),U))
    L=ps(pa((Z,add(O,theta)),sc(U,kappa)),(alpha,))
    need((s,P2,t,lam,alpha,a0,kappa,theta,mu0)==
         (f(2,6),f(4,6),f(6,3),f(5,2),f(6),f(0,4),f(5,6),f(0,2),f(4,4)),
         "calibrated parameter equality")
    need(U==(f(5,6),f(4,5)) and V==(f(5),f(4,6),f(0,5)) and L==(f(2,2),f(1,5)),
         "calibrated polynomials")
    X=(Z,O)
    Xm1=(f(-1),O)
    F4=ps(pm(pm(X,(neg(t),O)),U),pm(pa(X,U),V))
    F4m=mon(F4)
    need(sc(F4m,W0)==F4 and F4m==(f(3,4),f(2,6),f(2),O),"actual fourth cubic")
    f4one=at(F4,O)
    need(f4one==f(5,3) and at(F4m,O)==f(1,3)
         and f4one==neg(at(U,O)) and at(V,O)==at(U,O),
         "collision F4(1) rejection")
    emit("collision",{"s":s,"P":P2,"t":t,"lambda":lam,"k":k,"F4_at_1":f4one,
                      "rejected_without_Z_or_Hermite":True})
    N=ps(sc(pm(pm(X,L),cube(Xm1)),quot(mu0,W0)),pm(V,V))
    qn,R=dv(N,F4m)
    need(qn==(f(2,3),f(6,4),f(2,3)) and R==(f(5),f(1,6),f(6,2)),
         "checked first noncollision division")
    q=mon(R)
    _,line=dv(F4m,q)
    need(q==(f(1,6),f(1,2),O) and line==(f(1,4),f(2,6)),
         "checked second noncollision division")
    lastx=neg(quot(line[0],line[1]))
    last=at(q,lastx)
    need(lastx==tau and last==f(4,2) and gcd(F4m,N)==(O,),
         "all noncollision residues rejected")
    emit("noncollision",{"F4_monic":F4m,"N_over_W0":N,"first_quotient":qn,"first_remainder":R,
                         "second_remainder":line,"linear_root":lastx,"q_at_linear_root":last,
                         "gcd":[1],"collision_factors_not_divided_here":True})
    emit("scope",{"exact_late_extra_origin_chart_excluded":True,
                   "base_field_degree":2,"max_polynomial_degree":MAX_DEGREE,
                   "secondary_field_built":False,"role_scan":False,"higher_probes_run":False,
                   "no_extra_origin_fifth_or_sixth_excluded":False,
                   "no_unrestricted_bound_change":True})


if __name__=="__main__":
    main()
