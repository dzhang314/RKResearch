#!/usr/bin/env python3
"""Held true tenth leader and joint compensated gcd on two plus-pole fields."""
from hashlib import sha256
import json
from pathlib import Path
import resource

resource.setrlimit(resource.RLIMIT_CPU,(8,9))
resource.setrlimit(resource.RLIMIT_AS,(512 << 20,512 << 20))
CENSUS="erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-literal-quartic-five-singular-old-square-census-p61-selector"
NORMALIZED="erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-literal-quartic-ell-pole-normalized-old-square-p61-selector"
CHART="erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-symmetric-regular-f-projection"
CASES=("1e01","332e01")
PAID={"1e01":("2a","05","04"),"332e01":("3b2c","3a0c","1129")}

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
    s=read(NORMALIZED,"receipt.jsonl","29aad9d5eaccc203d4fb20891e4bb8a8d74812da47dda7d444d56027bf914ce8")
    for f in CASES:
        rows=[json.loads(line) for line in s.splitlines() if f'"factor":"{f}"' in line]
        assert len(rows)==1 and rows[0]["factor"]==f
        rr=rows[0]
        assert rr["status"]=="PAID normalized old square only"
        assert (rr["det"],rr["k"],rr["U"])==PAID[f] and rr["U"]!="-"

    src=read(CHART,"replay.py","6be3890b982ef39813c6f85e7f6ba8f46c616016dcca4d04a91f224262ed4791")
    stop="\nclass Chart:"
    assert src.count(stop)==1
    env={}
    exec(compile(src.split(stop,1)[0],"pinned residue field helpers only","exec"),env)

    src=read(CENSUS,"replay.py","72883f2bd529424ff4c5c328cf8b1b0bc1905fa05e8e3a645cb0d5edc42a56ad")
    start,stop="def check(env,factor):\n","    def vals(p):\n"
    assert src.count(start)==src.count(stop)==1
    body=src.split(start,1)[1].split(stop,1)[0]
    tail="    return one,zero,x,gcd,ev,wire,Q,f,D,m,J,e,j,q2,a,T,Zs,d,pi,chi,zeta,Phi\n"
    scope={"need":need,"ELL_POLES":frozenset(CASES)}
    exec(compile("def frame(env,factor):\n"+body+tail,"pinned old frame only","exec"),scope)
    return env,scope["frame"]

def check(env,frame,factor):
    one,zero,x,gcd,ev,wire,Q,f,D,m,J,e,j,q2,a,T,Zs,d,pi,chi,zeta,Phi=frame(env,factor)
    k,U=[ev(bytes.fromhex(w)) for w in PAID[factor][1:]]
    need(Phi==zero and U*pi*q2!=zero,"paid plus-pole scalar or old U")
    X1,X2=x-1,x-2
    Bold=X1*Q
    L=(Zs*4+2-e-X1*(4*chi))*pi/5
    Mp=X1*(4*Phi/5)-X2*q2
    C00=(14-3*x*x-3*x)*q2+X1*(x+2-e+3*q2)*4
    C0=x*Zs*4+T*(2*j/pi)
    Ep=x*x*4+J*Mp
    Ip=C0+D*Mp
    LB=x*(4*d)-J*(2*j/pi)
    need(C0==C00+x*X2*(2*Phi) and T*LB==x*x*D*4-C0*J,"exact scaled plus formulas")
    B=Ep*(3*j)+L*LB
    Ig,Gg=T*(3*j)+D*L,L*J
    need(Ig*Ep-Gg*Ip==T*B,"original head cross")
    assert B.degree()<=2
    def coeff(p,i):
        return p.get((i,),zero)
    def wires(p,n):
        return [wire(coeff(p,i)) for i in range(n)]
    b2=coeff(B,2)
    assert b2==3*j*(4+a*(4*Phi/5-q2))+(4*pi/5)*(zeta-chi)*(4*d-2*j*a/pi)
    out={"factor":factor,"Bstar":wires(B,3),"Bstar2":wire(b2)}
    if b2==zero:
        return {**out,"status":"OPEN true Bstar leader nonunit; projective infinity retained"}
    b=B.monic()
    assert b.degree()==2

    L1=-3*x/2
    C1=15*one/2+3*(4-e)/q2
    R1=X1*(-3*(3*x-1)/2+(Q*C1-3*(x+2-e))/q2)/3
    F1=x*x*(3-X2*C1)/(3*q2)
    Zm=X2*J/12
    scale2=X2/(12*q2)
    e1=X1*J*4/5
    i1=x*X2*2+X1*D*4/5
    support=b
    rems=[]
    for I,G in ((Ig,Gg),(Ip,Ep)):
        H=f*I+Bold*G
        W=H*(G+I*(4/q2))-(I*(F1+L1*Zm)+G*(R1-m*L1))*I*k-scale2*I*(I*e1-G*i1)*U
        assert H.degree()<=5 and W.degree()<=7
        cut,r=divmod(W,T)
        need(r==0 and cut*T==W,"exact primitive old late division")
        assert cut.degree()<=5
        rem=cut%b
        rems.append(wires(rem,2))
        support=gcd(support,rem)
    return {**out,"cut_remainders":rems,"common":wires(support,support.degree()+1),
            "status":"EMPTY on paid tenth" if support.degree()==0 else "OPEN positive common tenth gcd"}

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
    print("excluded geometric r residues on the two paid fields",covered,"of 3",flush=True)
    print("No other field, old square replay, or later stage",flush=True)

if __name__=="__main__":
    main()
