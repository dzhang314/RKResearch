#!/usr/bin/env python3
"""Held true tenth tests at the three paid compensated old-square factors."""
from hashlib import sha256
import json
from pathlib import Path
import resource

resource.setrlimit(resource.RLIMIT_CPU,(8,9))
resource.setrlimit(resource.RLIMIT_AS,(512 << 20,512 << 20))
CENSUS="erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-literal-quartic-five-singular-old-square-census-p61-selector"
CHART="erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-symmetric-regular-f-projection"
CASES=("1501","080101","083b01")
# k, u, eta determinant, D multiplication determinant, plus denominator
PAID={
    "1501":("1b","3c","09","0b","18"),
    "080101":("1411","0d16","1514","0911","0b13"),
    "083b01":("2a0d","2b32","201e","3310","1123"),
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
        a=[json.loads(line) for line in s.splitlines() if f'"factor":"{f}"' in line]
        assert len(a)==1 and a[0]["factor"]==f
        row=a[0]
        assert (row["old-rank"],row["aug-rank"],row["eta-minor"])==(2,2,[0,1])
        assert row["status"]=="PAID old squares; tenth not tested"
        assert (row["k"],row["u"],row["eta-det"],row["geometry"]["Dnorm"],row["ell-den"])==PAID[f]
        assert all(v!="-" for v in PAID[f][2:])

    src=read(CHART,"replay.py","6be3890b982ef39813c6f85e7f6ba8f46c616016dcca4d04a91f224262ed4791")
    stop="\nclass Chart:"
    assert src.count(stop)==1
    env={}
    exec(compile(src.split(stop,1)[0],"pinned residue field helpers only","exec"),env)

    src=read(CENSUS,"replay.py","72883f2bd529424ff4c5c328cf8b1b0bc1905fa05e8e3a645cb0d5edc42a56ad")
    start,stop="def check(env,factor):\n","    def vals(p):\n"
    assert src.count(start)==src.count(stop)==1
    body=src.split(start,1)[1].split(stop,1)[0]
    # Stop before all quotient multiplication matrices and old square solves.
    tail="    return K,one,zero,x,gcd,ev,wire,Q,f,D,P,m,J,e,j,q2,T,Zs,pi,chi,Phi\n"
    scope={"need":need,"ELL_POLES":frozenset()}
    exec(compile("def frame(env,factor):\n"+body+tail,"pinned old frame only","exec"),scope)
    return env,scope["frame"]

def quotient(p,d,bound):
    q,rem=divmod(p,d)
    assert rem==0 and q*d==p and q.degree()<=bound
    return q

def check(env,frame,factor):
    K,one,zero,x,gcd,ev,wire,Q,f,D,P,m,J,e,j,q2,T,Zs,pi,chi,Phi=frame(env,factor)
    old=PAID[factor]
    k,u=(ev(bytes.fromhex(w)) for w in old[:2])
    need(Phi!=zero and wire(Phi)==old[4],"original plus denominator")
    if factor=="080101":
        assert T==Q
    else:
        assert T(one)==zero

    X1,X2=x-1,x-2
    Bstar=X1*Q
    wh=x*x*X1*(3*x-7)/3
    WV=(14-3*x*x-3*x)/12
    Zm=X2*J/12
    assert X2*D==12*m+12*WV and P-m*f==wh+Bstar*Zm

    L1,L2=-3*x/2,X2
    C1=15*one/2+3*(4-e)/q2
    R0=f-Bstar*(4/q2)
    R1=X1*(-3*(3*x-1)/2+(Q*C1-3*(x+2-e))/q2)/3
    R2=X1*(3*x-7+Q/q2)/3
    F1=x*x*(3-X2*C1)/(3*q2)
    F2=f/(3*q2)
    assert f*R1+L1*wh==Bstar*F1 and f*R2+L2*wh==Bstar*F2
    Rs,qs=R0+R1*k+R2*u,L1*k+L2*u

    ell=q2/Phi
    KV=WV+quotient(X1*((3*x-7)*q2+Q),X2,2)/(3*q2)
    Mp=X1*4/5-X2*ell
    L=(Zs*4+2-e-X1*(4*chi))*pi/5
    C0=x*X2*2+KV*(12*ell)
    Ep=x*x*(4*ell/q2)+J*Mp
    LB=quotient(x*x*D*(4*ell/q2)-C0*J,T,1)
    B10=Ep*(3*j)+L*LB
    assert B10.degree()<=2
    need(B10.degree()==2,"true tenth leader nonunit: possible projective tenth")
    B=B10.monic()
    need(B.degree()==2,"tenth monic form")
    def coeffs(p,n):
        return [wire(p.get((i,),zero)) for i in range(n)]
    if factor=="1501":
        # Literal holdout: compare the independently hand-reduced unscaled formulas.
        assert coeffs(KV,3)==["15","13","2a"]
        assert coeffs(Ep,3)==["3c","0b","18"] and coeffs(LB,2)==["22","25"]
        assert coeffs(B10,3)==["12","37","0c"] and coeffs(B,3)==["20","1e","01"]

    out={"factor":factor,"B10":coeffs(B10,3),"raw":[],"cut":[]}
    support=B
    for I,G in ((T*(3*j)+D*L,L*J),(C0+D*Mp,Ep)):
        H=f*I+Bstar*G
        S=H**2-H*I*Rs-qs*I*(P*I-m*H)
        Sstar=H*(G+I*(4/q2))-I*(
            (I*(F1+L1*Zm)+G*(R1-m*L1))*k+
            (I*(F2+L2*Zm)+G*(R2-m*L2))*u)
        assert H.degree()<=5 and S.degree()<=10 and Sstar.degree()<=7
        assert S==Bstar*Sstar
        cut=quotient(Sstar,T,5)
        assert S==Bstar*T*cut
        raw,rem=S%B,cut%B
        out["raw"].append(coeffs(raw,2))
        out["cut"].append(coeffs(rem,2))
        support=gcd(support,rem)
    if factor=="1501":
        assert out["raw"][0]==["1a","0f"] and B(K(43))==K(60)
        assert gcd(B,x*15+26).degree()==0
    return {**out,"common":coeffs(support,support.degree()+1),
            "status":"EMPTY on paid tenth" if support.degree()==0 else "OPEN residual common tenth roots"}

def main():
    env,frame=inputs()
    covered=0
    for f in CASES:
        try:
            out=check(env,frame,f)
        except Open as e:
            out={"factor":f,"status":"OPEN "+str(e)}
        covered+=(len(bytes.fromhex(f))-1)*int(out["status"]=="EMPTY on paid tenth")
        print(json.dumps(out,sort_keys=True,separators=(",",":")),flush=True)
    print("excluded geometric r residues on the three paid fields",covered,"of 5",flush=True)
    print("No other field, old norm replay, ell pole or later stage tested",flush=True)

if __name__=="__main__":
    main()
