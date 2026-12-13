#!/usr/bin/env python3
"""Only sixth no-origin unit-fit p7 residue equations; exact stdlib product algebra."""

import importlib.util
import json
from hashlib import sha256
from os import environ, pathsep
from pathlib import Path, PurePosixPath
from sys import argv

PREFIX = "dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-"
PINS = (
    (PREFIX + "sixth-no-extra-origin-exact-rows-and-unit-fits-support", "71235a5e59e743be2db257da3147aee90650125e492c2e3f69017623706a6f8a"),
    (PREFIX + "later-fourth-late-origin-p7-f49-independent-check", "826c4c5080d01a79a9494da0ae95bccb76c5206fe24b74cc461f0b244d23f22e"),
    (PREFIX + "later-fourth-late-origin-p7-stage-a", "5fcd5fd02b7df3df8c4b3f27eed8453309ab1fa4f397485c46e159c04e479799"),
)
RECEIPTS = (
    (PREFIX + "later-fourth-late-origin-p7-f49-independent-check", "REPLAY_OBSERVED.sha256", "12242d3c0a5afee32c156be73a0de46c2d36fec8b02d0e88010b5de27ec19945"),
    (PREFIX + "later-fourth-late-origin-p7-f49-independent-check", "f49.stdout", "4e565d300527437bd2789b44caf63ce2ad7172e728189dde30adf4fcc137252a"),
    (PREFIX + "later-fourth-late-origin-p7-f49-independent-check", "f49.stderr", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"),
    (PREFIX + "later-fourth-late-origin-p7-stage-a", "REPLAY_OBSERVED.sha256", "a8be7f0702b6270d404681bb170ee92d65ff78c22c0b23564d4cf15aff62927d"),
    (PREFIX + "later-fourth-late-origin-p7-stage-a", "first3.stdout", "436ced5d8224e14fce2f70d7d0bcde044c2f5d391a525f99f5ea3af3691f839f"),
    (PREFIX + "later-fourth-late-origin-p7-stage-a", "first3.stderr", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"),
)
ENGINE_SOURCE = "01a8c80714762d9bf545d26beca074d8bf3cfd32810d8a4c598b4c847d181310"
X_OPERATION_CAP = 20
BASE = None


def need(ok, name, detail=None):
    if not ok:
        raise ValueError((name,detail))


def sha(data):
    return sha256(data).hexdigest()


def emit(tag,obj):
    print(tag+" "+json.dumps(obj,sort_keys=True,separators=(",",":")),flush=True)


def check_manifest(folder, data):
    seen = set()
    rows=data.decode("ascii").splitlines()
    need(1<=len(rows)<=12,"manifest row cap",folder.name)
    for row in rows:
        h, rel = row.split(maxsplit=1)
        rel=rel.removeprefix("*")
        p=PurePosixPath(rel)
        need(len(h)==64 and len(p.parts)>0 and not p.is_absolute()
             and ".." not in p.parts and rel not in seen,"safe exact manifest row",rel)
        need(sha((folder/rel).read_bytes())==h,"parent payload digest",(folder.name,rel))
        seen.add(rel)
    return len(rows)


def verify():
    here=Path(__file__).resolve().parent
    need((here/"PINNED.tsv").read_text()=="packet\tmanifest_sha256\n"+
         "".join(n+"\t"+d+"\n" for n,d in PINS),"exact mathematical pin table")
    need((here/"RECEIPT-PINS.tsv").read_text()=="packet\tartifact\tsha256\n"+
         "".join(n+"\t"+a+"\t"+d+"\n" for n,a,d in RECEIPTS),"exact observed pin table")
    roots=environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep)
    need(all(roots) and 1<=len(roots)<=4,"bounded input roots")
    roots=[Path(r).resolve() for r in roots]
    folders={}
    checked=[]
    for packet,h in PINS:
        for root in roots:
            folder=root/packet
            path=folder/"SHA256SUMS"
            if path.is_file():
                data=path.read_bytes()
                if sha(data)==h:
                    checked.append((packet,h,check_manifest(folder,data)))
                    folders[packet]=folder
                    break
        need(packet in folders,"missing pinned manifest",packet)
    observed={}
    for packet,a,h in RECEIPTS:
        data=(folders[packet]/a).read_bytes()
        need(sha(data)==h,"observed artifact mismatch",(packet,a))
        observed[packet,a]=data
    for packet in (PINS[1][0],PINS[2][0]):
        check_manifest(folders[packet],observed[packet,"REPLAY_OBSERVED.sha256"])
    need(not observed[PINS[1][0],"f49.stderr"] and not observed[PINS[2][0],"first3.stderr"],
         "empty observed stderrs")
    logs=observed[PINS[1][0],"f49.stdout"].decode("ascii").splitlines()
    rec,=[json.loads(s[13:]) for s in logs if s.startswith("noncollision ")]
    need(rec["F4_monic"]==[[3,4],[2,6],[2,0],[1,0]] and rec["gcd"]==[1],
         "checked numerical unit-coordinate ingress")
    logs=observed[PINS[2][0],"first3.stdout"].decode("ascii").splitlines()
    factors=[json.loads(s[7:]) for s in logs if s.startswith("factor ")]
    keep=[x for x in factors if not x["proved_unit_guard_hits"]]
    need(len(keep)==1 and keep[0]["coefficients_ascending"]==[3,2,1]
         and keep[0]["multiplicity"]==1,"single exact F49 support")
    src=folders[PINS[1][0]]/"f49.py"
    need(sha(src.read_bytes())==ENGINE_SOURCE,"pinned ground arithmetic source")
    spec=importlib.util.spec_from_file_location("checked_base_f49",src)
    need(spec is not None and spec.loader is not None,"base import specification")
    engine=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(engine)
    need(engine.P==7 and engine.mul(engine.u,engine.u)==engine.f(4,5),"verified F49 basis")
    emit("exact input pins",checked)
    return engine


def bxgcd(a,b):
    """Ground polynomial Bézout with the independently checked prior primitives."""
    B=BASE
    ao,bo=a,b
    p,q=(B.O,),()
    s,t=(),(B.O,)
    for j in range(9):
        if not b:
            need(bool(a),"zero ground gcd")
            lead=B.inv(a[-1])
            g,l,r=B.sc(a,lead),B.sc(p,lead),B.sc(s,lead)
            need(B.pa(B.pm(l,ao),B.pm(r,bo))==g,"ground Bézout multiplication-back")
            need(not B.dv(ao,g)[1] and not B.dv(bo,g)[1],"ground gcd divides both")
            return g,l,r
        k,rem=B.dv(a,b)
        a,b=b,rem
        p,q=q,B.ps(p,B.pm(k,q))
        s,t=t,B.ps(s,B.pm(k,t))
    raise ValueError("ground Euclid cap")


class Split(Exception):
    def __init__(self,g,label):
        self.g,self.label=g,label


class Algebra:
    """Squarefree product algebra in the fourth clock; no point enumeration."""
    def __init__(self,g):
        B=BASE
        self.mod=B.mon(g)
        need(2<=len(self.mod)<=4,"d quotient degree cap",self.mod)
        self.zero=()
        self.one=(B.O,)
        self.d=self.red((B.Z,B.O))

    def red(self,a):
        return BASE.dv(BASE.trim(a),self.mod)[1]

    def c(self,a,b=0):
        return self.red((BASE.f(a,b),))

    def add(self,a,b):
        return self.red(BASE.pa(a,b))

    def sub(self,a,b):
        return self.red(BASE.ps(a,b))

    def mul(self,a,b):
        return self.red(BASE.pm(a,b))

    def neg(self,a):
        return self.sub(self.zero,a)

    def inv(self,a,label,pivot=False):
        need(bool(a),"unexpected zero divisor for inversion",label)
        g,s,_=bxgcd(a,self.mod)
        if g!=self.one:
            need(g!=self.mod,"nonzero represented by zero modulo the d component",label)
            if pivot:
                raise Split(g,label)
            raise ValueError(("proved denominator lost",label,g))
        r=self.red(s)
        need(self.mul(r,a)==self.one,"quotient inversion multiplication-back",label)
        return r

    def div(self,a,b,label):
        return self.mul(a,self.inv(b,label))

    def pow(self,a,n):
        need(0<=n<=6,"bounded quotient exponent",n)
        h=self.one
        for _ in range(n):
            h=self.mul(h,a)
        return h


class Poly:
    def __init__(self,A):
        self.A=A
        self.zero=()
        self.one=(A.one,)

    def trim(self,p):
        q=list(p)
        while q and not q[-1]:
            q.pop()
        need(len(q)<=X_OPERATION_CAP+1,"auxiliary polynomial degree cap",len(q)-1)
        return tuple(q)

    def add(self,a,b):
        A=self.A
        return self.trim(A.add(a[i] if i<len(a) else (),b[i] if i<len(b) else ())
                         for i in range(max(len(a),len(b))))

    def sub(self,a,b):
        return self.add(a,tuple(self.A.neg(x) for x in b))

    def sc(self,a,x):
        return self.trim(self.A.mul(x,c) for c in a)

    def mul(self,a,b):
        if not a or not b:
            return ()
        need(len(a)+len(b)-2<=X_OPERATION_CAP,"auxiliary product degree cap")
        A=self.A
        out=[()]*(len(a)+len(b)-1)
        for i,ai in enumerate(a):
            for j,bj in enumerate(b):
                out[i+j]=A.add(out[i+j],A.mul(ai,bj))
        return self.trim(out)

    def at(self,a,x):
        A=self.A
        z=()
        for c in reversed(a):
            z=A.add(c,A.mul(z,x))
        return z

    def J(self,a):
        need(len(a)<7,"primitive degree and seven-adic denominators")
        return self.trim(((),)+tuple(self.A.div(c,self.A.c(i+1),("primitive",i+1))
                                     for i,c in enumerate(a)))

    def dv(self,a,b,tag,pivot=True):
        need(bool(b),"zero X polynomial divisor",tag)
        A=self.A
        lead=A.inv(b[-1],tag,pivot)
        r=a
        q=[()]*max(0,len(a)-len(b)+1)
        while r and len(r)>=len(b):
            j=len(r)-len(b)
            c=A.mul(r[-1],lead)
            q[j]=c
            z=self.sub(r,((),)*j+self.sc(b,c))
            need(len(z)<len(r),"exact quotient degree descent",tag)
            r=z
        q=self.trim(q)
        need(self.add(self.mul(q,b),r)==a,"X polynomial division multiplication-back",tag)
        return q,r

    def exact(self,a,b,tag,pivot=False):
        q,r=self.dv(a,b,tag,pivot)
        need(not r,"nonzero exact-division remainder",tag)
        return q

    def red(self,a,b,tag):
        return self.dv(a,b,tag,False)[1]

    def xgcd(self,a,b,tag):
        ao,bo=a,b
        p,q=self.one,self.zero
        s,t=self.zero,self.one
        for i in range(12):
            if not b:
                need(bool(a),"zero gcd path",tag)
                c=self.A.inv(a[-1],(tag,"monic"),True)
                g,l,r=self.sc(a,c),self.sc(p,c),self.sc(s,c)
                need(self.add(self.mul(l,ao),self.mul(r,bo))==g,"X Bézout multiplication-back",tag)
                need(not self.dv(ao,g,tag,False)[1] and not self.dv(bo,g,tag,False)[1],
                     "X gcd divides both",tag)
                return g,l,r
            k,rr=self.dv(a,b,(tag,i),True)
            a,b=b,rr
            p,q=q,self.sub(p,self.mul(k,q))
            s,t=t,self.sub(s,self.mul(k,t))
        raise ValueError(("bounded X Euclid exhausted",tag))


def solve(mod):
    A=Algebra(mod)
    P=Poly(A)
    d=A.d
    one=A.one
    c=A.c(5,6)
    U=(c,A.c(4,5))
    V=(A.c(5), A.c(4,6), A.c(0,5))
    t=A.c(6,3)
    S0=A.c(2,6)
    P0=A.c(4,6)
    W0=A.c(2,2)
    X=((),one)
    Xm1=(A.c(-1),one)
    Xmd=(A.neg(d),one)
    Xmt=(A.neg(t),one)
    Q2=(P0,A.neg(S0),one)
    W3=P.mul(Q2,Xmt)
    W4=P.mul(W3,Xmd)
    p0=P.mul(X,Q2)
    p1=P.mul(X,W3)
    p2=P.mul(X,W4)
    JP2=P.J(p2)
    X1cub=P.mul(P.mul(Xm1,Xm1),Xm1)
    P4=P.mul(X1cub,Xm1)
    P4d=P.at(P4,d)
    d1=A.sub(d,one)
    w_d=A.div(P4d,d1,"actual fourth head")
    A1=A.add(one,A.div(P.at(U,d),d,"actual fourth clock D"))
    eta=A.div(P.at(V,d),d,"actual fourth diagonal formula")
    A.inv(eta,"prior p7 unit fourth diagonal")
    need(P.at(P.sub(P.mul(P.mul(X,Xmt),U),P.mul(P.add(X,U),V)),d)==(),
         "input d really has true residue F4")
    Q=P.at(P.J(p0),one)
    M=P.at(P.J(p1),one)
    W31=P.at(W3,one)
    W41=P.at(W4,one)
    E=A.sub(A.mul(A.sub(one,t),Q),A.mul(A1,M))
    A.inv(E,"prior unit E")
    dE=A.mul(d,E)
    dEc=A.div(dE,c,"U(0)")
    L=P.sc(P.exact(P.sub(P.mul(Xmt,U),P.sc(V,A1)),Xmd,"fifth affine quotient"),
           A.neg(A.div(d,c,"U(0)")))
    # Integral residue R3 interpolation.  The monic quotient inversion
    # uses W4(1), not differences involving the actual unknown fifth clock.
    invx=P.sc(P.exact(P.sub(W4,(W41,)),Xm1,"W4 inverse numerator"),
              A.neg(A.inv(W41,"W4(1)")))
    invx=P.red(invx,W4,"reduce inverse")
    need(P.red(P.mul(invx,Xm1),W4,"check inverse")==P.one,"inverse modulo W4")
    invcube=P.red(P.mul(P.mul(invx,invx),invx),W4,"reduce inverse cube")
    R3=P.red(P.sc(P.mul(JP2,invcube),A.c(-1)),W4,"grade-five prefit remainder")
    numer5=P.add(P.mul(Xm1,JP2),P.mul(P4,R3))
    G5pref=P.exact(numer5,W4,"prefit paid proper roots")
    F5p=P.sub(P.mul(P.mul(X,Xm1),L),G5pref)
    b=A.inv(A.sub(one,d),"1-d for independent Hermite check")
    R31=P.at(R3,one)
    herm=A.add(A.c(5,3),A.add(A.mul(A.c(3,6),b),A.mul(A.c(1,6),A.mul(b,b))))
    need(R31==herm,"independent prefitted R3(1) evaluation")
    # Fifth proper K p1, including its monic factor (X-d).
    Xmde=P.sub(X,(A.add(d,eta),))
    K5=P.add(P.mul(Xm1,P.sub(P.mul(P.sub(Xmde,L),V),P.mul(P.mul(X,Xmde),L))),
             P.sc(P4,A.div(A.mul(A.mul(A.mul(eta,eta),d),d1),P4d,"P4(d)")))
    F5k=P.exact(K5,Xmd,"prior fourth root of K5")
    need(len(F5k)==4,"nonzero leading cubic")
    A.inv(F5k[-1],"proved unit K5 leader")
    A.inv(P.at(K5,()),"proved unit K5 constant")
    # Actual first pole formulas, all potential X collisions retained.
    H1=P.exact(P.sub(P.sub(P.sc(X,A.add(d,eta)),P.mul(X,X)),V),Xmd,"pole-affine quotient")
    Num=P.sub((A.mul(A.sub(A.sub(one,d),eta),M),),P.sc(H1,dEc))
    den=A.mul(A.mul(A.mul(eta,eta),d),W31)
    Omega=P.sc(Num,A.neg(A.div(w_d,den,"actual pole head affine")))
    lin=P.add(P.add(P.sc(Omega,R31),P.sc(X,dEc)),(P.at(JP2,one),))
    Kp=P.sub(P.sc(P.mul(P.sub(P.sub(P.one,X),L),P4),dE),
             P.sc(P.mul(P.mul(P.mul(L,L),Omega),Xm1),A.mul(c,W41)))
    polys=[F5k,F5p,lin,Kp]
    need(all(len(v)-1<=m for v,m in zip(polys,(3,3,1,5))),
         "four actual fifth-variable degree caps")
    # Fold the gcd with Bézout across all four original polynomials.
    g=polys[0]
    cert=[P.one]
    for idx,bp in enumerate(polys[1:],start=1):
        h,left,right=P.xgcd(g,bp,("four necessary polynomials",idx))
        cert=[P.mul(left,r) for r in cert]+[right]
        g=h
    back=P.zero
    for i,(v,coef) in enumerate(zip(polys,cert)):
        back=P.add(back,P.mul(v,coef))
        need(not P.dv(v,g,("final gcd divides",i),False)[1],"gcd divisibility",i)
    need(back==g,"full four-polynomial Bézout multiplication-back")
    # Keep all multiplicities for each actual residue-collision possibility.
    rest=g
    collisions=[]
    markers=(("pole",Xm1),("fourth",Xmd),("third",Xmt),("first_or_second",Q2))
    for label,marker in markers:
        part=P.one
        for j in range(5):
            hit,_,_=P.xgcd(rest,marker,("collision accounting",label,j))
            if hit==P.one:
                break
            part=P.mul(part,hit)
            rest=P.exact(rest,hit,("retain full collision power",label),False)
        else:
            raise ValueError(("collision accounting cap",label))
        collisions.append((label,part))
    product=rest
    for _,part in collisions:
        product=P.mul(product,part)
    need(product==g,"exact retained collision partition")
    return {"mod_d":mod,"polynomials":polys,"gcd":g,"bezout":cert,
            "collision_factors":collisions,"other_residue_factors":rest,
            "actual_collision_factors_retained":True}


def main():
    global BASE
    need(len(argv)==1,"no command line arguments")
    BASE=verify()
    B=BASE
    f=(B.f(3,4),B.f(2,6),B.f(2),B.O)
    derivative=B.trim(B.S(i,x) for i,x in enumerate(f) if i>0)
    radical,r=B.dv(f,B.gcd(f,derivative))
    need(not r and B.gcd(radical,B.trim(B.S(i,x) for i,x in enumerate(radical) if i>0))
         ==(B.O,),"exact fourth modulus radical")
    pending=[radical]
    reports=[]
    splits=[]
    while pending:
        mod=pending.pop(0)
        try:
            reports.append(solve(mod))
        except Split as exc:
            need(len(splits)<2,"product split cap",exc.label)
            left=B.mon(exc.g)
            right,r=B.dv(mod,left)
            need(not r and len(left)>1 and len(right)>1 and B.gcd(left,right)==(B.O,),
                 "complete coprime d split",exc.label)
            splits.append((mod,exc.label,left,right))
            pending.extend((left,right))
    product=(B.O,)
    for rec in reports:
        product=B.pm(product,rec["mod_d"])
    need(1<=len(reports)<=3 and product==radical,"full d coverage, no omitted factors")
    for split in splits:
        emit("d split",split)
    for rec in reports:
        emit("d component",rec)
    done=all(len(rec["gcd"])==1 for rec in reports)
    emit("scope",{"unit_fit_sixth_residues_all_rejected":done,"d_components":len(reports),
                  "d_product_verified":True,"no_collision_dropped":True,
                  "all_bezout_identities_verified":True,"role_scan":False,
                  "no_nonunit_fit_conclusion":True,"no_unrestricted_bound_change":True})


if __name__=="__main__":
    main()
