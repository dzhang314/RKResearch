#!/usr/bin/env python3
"""Held compensated old-square solve on the two authenticated plus-pole fields."""
from hashlib import sha256
import json
from pathlib import Path
import resource

resource.setrlimit(resource.RLIMIT_CPU,(8,9))
resource.setrlimit(resource.RLIMIT_AS,(512 << 20,512 << 20))
CENSUS="erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-literal-quartic-five-singular-old-square-census-p61-selector"
CHART="erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-symmetric-regular-f-projection"
CASES=("1e01","332e01")
# Z_s determinant, E_1 coefficients, E_0 coefficients, all from the old receipt.
OLD={
    "1e01":("25",["34","05"],["3b","39"]),
    "332e01":("1d01",["1237","1012"],["0e32","3923"]),
}

class Open(Exception):
    pass

def need(x,label):
    if not x:
        raise Open(label)

def read(slug,fn,digest):
    p=Path(__file__).resolve().parent.parent/slug/fn
    with p.open("rb") as f:
        b=f.read(32769)
    assert len(b)<=32768 and sha256(b).hexdigest()==digest
    return b.decode("utf-8")

def inputs():
    s=read(CENSUS,"receipt.jsonl","047a71053a3d1378ec36d817aa32fe3b07cec5541fe9af28646c6a5aa9a6e259")
    for f in CASES:
        rows=[json.loads(line) for line in s.splitlines() if f'"factor":"{f}"' in line]
        assert len(rows)==1 and rows[0]["factor"]==f
        row=rows[0]
        assert (row["old-rank"],row["aug-rank"],row["eta-minor"])==(1,2,[0,1])
        assert row["status"]=="OPEN further old coefficient valuation needed"
        assert row["ell-den"]=="-" and row["col2"]==["-","-"]
        assert row["geometry"]["actual ell pole if realized"]
        assert (row["eta-det"],row["col1"],row["rhs"])==OLD[f]
        assert row["geometry"]["Znorm"]==OLD[f][0]!="-" and row["geometry"]["T2"]!="-"

    src=read(CHART,"replay.py","6be3890b982ef39813c6f85e7f6ba8f46c616016dcca4d04a91f224262ed4791")
    stop="\nclass Chart:"
    assert src.count(stop)==1
    env={}
    exec(compile(src.split(stop,1)[0],"pinned residue field helpers only","exec"),env)

    src=read(CENSUS,"replay.py","72883f2bd529424ff4c5c328cf8b1b0bc1905fa05e8e3a645cb0d5edc42a56ad")
    start,stop="def check(env,factor):\n","    def vals(p):\n"
    assert src.count(start)==src.count(stop)==1
    body=src.split(start,1)[1].split(stop,1)[0]
    tail="    return one,zero,x,ev,wire,Q,f,D,J,e,j,q2,T,Zs,pi,xi,zeta,Phi\n"
    scope={"need":need,"ELL_POLES":frozenset(CASES)}
    exec(compile("def frame(env,factor):\n"+body+tail,"pinned old frame only","exec"),scope)
    return env,scope["frame"]

def cross(v,w):
    return v[0]*w[1]-v[1]*w[0]

def check(env,frame,factor):
    one,zero,x,ev,wire,Q,f,D,J,e,j,q2,T,Zs,pi,xi,zeta,Phi=frame(env,factor)
    z_wire,e1_wire,e0_wire=OLD[factor]
    need(Phi==zero and pi*q2*T(2*one)!=zero,"original denominator or pole status")
    # Use the archived unit, but demand its literal two-coordinate multiply-back.
    zd=ev(bytes.fromhex(z_wire))
    need(zd!=zero,"safe Z_s determinant")
    z1=Zs.get((1,),zero)
    Zadj=-(x*z1)+(Zs.get((0,),zero)-T.get((1,),zero)*z1)
    assert (Zs*Zadj-zd)%T==0
    Zinv=Zadj/zd
    eta=(x*Zinv)%T
    assert (Zs*eta-x)%T==(D*eta-J)%T==0

    def vals(poly):
        p=poly%T
        return [p.get((i,),zero) for i in range(2)]
    X1,X2=x-1,x-2
    Bstar=X1*Q
    V=(f+Bstar*eta)%T
    WV=(14-3*x*x-3*x)/12
    C1=15*one/2+3*(4-e)/q2
    R1=X1*(-3*(3*x-1)/2+(Q*C1-3*(x+2-e))/q2)/3
    R2=X1*(3*x-7+Q/q2)/3
    F1=x*x*(3-X2*C1)/(3*q2)
    F2=f/(3*q2)
    E0=V*(eta+4/q2)
    E1=F1+eta*(R1-3*x*WV/2)
    E2=F2+eta*(R2+X2*WV)
    a,b=vals(E0),vals(E1)
    assert [wire(v) for v in a]==e0_wire and [wire(v) for v in b]==e1_wire

    # Verify the genuine signs and polynomial multiply-back at the selected fields.
    P2=x*(3*x*x-15*x+20)
    C=-4*zeta-8+6*e-3*j
    bracket=x*(2-x)*Zs*4+Bstar*4-P2*q2
    assert C*pi-2*j==-2*pi*Phi
    assert bracket==X2*(x*X2*C-(x*xi-1)*(2*j))
    assert bracket==X2*(T*C-(x*xi-1)*(2*pi*Phi))
    assert (Zs*E2*(12*q2)-x*bracket)%T==0
    E2sharp=(-x*x*X2**2*Zinv/(6*q2))%T
    assert (Zs*E2sharp+x*x*X2**2/(6*q2))%T==0
    assert (E2-E2sharp*Phi)%T==0
    c=vals(E2sharp)
    assert any(v!=zero for v in c)
    d,aa,kk=cross(b,c),cross(b,a),cross(a,c)
    assert aa!=zero
    out={"factor":factor,"E2sharp":[wire(v) for v in c],"det":wire(d),
         "adj_u":wire(aa),"adj_k":wire(kk)}
    if d==zero:
        return {**out,"status":"OPEN repaired determinant nonunit",
                "valuations":"at actual point: v(delta)>0, v(U)=-v(delta), v(u)=-v(Phi)-v(delta)"}
    k,U=kk/d,aa/d
    assert U!=zero and all(a[i]==b[i]*k+c[i]*U for i in range(2))
    return {**out,"k":wire(k),"U":wire(U),"status":"PAID normalized old square only",
            "valuations":"v(k)>=0, v(U)=0, v(u)=-v(Phi)<0"}

def main():
    env,frame=inputs()
    count=0
    for f in CASES:
        try:
            out=check(env,frame,f)
        except Open as e:
            out={"factor":f,"status":"OPEN "+str(e)}
        count+=(len(bytes.fromhex(f))-1)*int(out["status"]=="PAID normalized old square only")
        print(json.dumps(out,sort_keys=True,separators=(",",":")),flush=True)
    print("normalized old square paid of three geometric residues",count,flush=True)
    print("No tenth test, further field, or exclusion",flush=True)

if __name__=="__main__":
    main()
