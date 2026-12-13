#!/usr/bin/env python3
"""Held compensated old-square classification on the five singular factors only."""
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import resource

resource.setrlimit(resource.RLIMIT_CPU,(8,9))
resource.setrlimit(resource.RLIMIT_AS,(512 << 20,512 << 20))
CHART="erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-symmetric-regular-f-projection"
JOINT="erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-literal-quartic-integral-r-joint-three-form-p61-selector"
CASES=("1501","1e01","080101","083b01","332e01")
ELL_POLES={"1e01","332e01"}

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
    s=read(JOINT,"receipt.txt","ad92b53e38b043985cacae632ba0498e485e30fdc770383353bab63d83e9447c")
    a=[]
    for line in s.splitlines():
        tok=line.split()
        if tok and tok[0]=="factor" and tok[1] in CASES:
            f=tok[1]
            expected="E,old-square,all-square-1" if f in ELL_POLES else "old-square,all-square-0,all-square-1"
            assert tok[-2:]==[expected,"OPEN"]
            a.append(f)
    assert tuple(a)==CASES and sum(len(bytes.fromhex(f))-1 for f in a)==8
    src=read(CHART,"replay.py","6be3890b982ef39813c6f85e7f6ba8f46c616016dcca4d04a91f224262ed4791")
    m="\nclass Chart:"
    assert src.count(m)==1
    g={}
    exec(compile(src.split(m,1)[0],"pinned fixed-field helpers only","exec"),g)
    return g

def cross(a,b):
    return a[0]*b[1]-a[1]*b[0]

def rank2(A,B,zero):
    return 2 if cross(A,B)!=zero else int(any(a!=zero for a in A+B))

def check(env,factor):
    cf=bytes.fromhex(factor)
    modulus=env["Poly"].from_dict({(i,):a for i,a in enumerate(cf)},
               (env["symbols"]("rbar"),),domain=env["GF"](61))
    need(modulus.is_monic and modulus.is_irreducible and 1<=modulus.degree()<=2,
         "authenticated small residue field")
    K=env["Ext"](modulus)
    one,zero,r=K.one,K.zero,K.generator
    def ev(zs):
        v=zero
        for a in reversed(zs):
            v=v*r+K(int(a)%61)
        return v
    def wire(v):
        a=[int(x)%61 for x in reversed(v.rep.to_list())]
        assert len(a)<len(cf) and ev(a)==v
        return bytes(a).hex() if v!=zero else "-"
    assert ev(cf)==zero
    R,x=env["ring"]("X",K)
    gcd=env["pgcd"]
    fr=r*r*(2-r)
    h=2+28*r-14*r*r
    need(fr*h!=zero,"initial harmonic denominator")
    j,e,q2=-2*r*(2-r)/h,2-2*r/h,2*r*r/h
    need(j*q2!=zero,"harmonic constant/Q(2)")
    Q=x*x-x*e+j
    f=x*x*(2-x)
    a=3*h/fr
    kap=(h/fr-1)/4
    D=(x-1)*a-6*x-2
    P=R.from_dict({(i,):K(v) for i,v in enumerate((1,43,24,7,1,46))})
    m=(x-1)/3+(x-1)*(x-2)*kap
    N=R.from_dict({(i,):K(v) for i,v in enumerate((55,44,0,9,6)) if v})
    J=(x-r)*a
    xi,gam=one/(2-r),20-8*e+3*j
    zeta=(27-11*r-(2-r)**2*(14*one/3))/h
    d,c=D[1,]-a*zeta,19*one/2-22/r
    need(d*c*(1-2*xi)!=zero,"old secant leader or late product")
    pi=c/d
    T=x*x-x*(2+xi*pi)+pi
    Zs=(x-2)*zeta+gam/4
    chi=one-3*j/(2*pi)
    Phi=2*zeta-2*chi/3-3*e+3*j/2+14*one/3
    need((Phi==zero)==(factor in ELL_POLES),"ell denominator status mismatches authenticated receipt")
    assert Q(2*one)==q2 and (x-2)*N==12*P+x**3*(3*x*x-15*x+20)
    assert N-f*D==(x-1)*Q*J and x*D-J*Zs==T*d
    def vals(p):
        p=p%T
        return [p.get((0,),zero),p.get((1,),zero)]
    def mult(p):
        col0,col1=vals(p),vals(p*x)
        return [[col0[i],col1[i]] for i in range(2)]

    zrows,drows=mult(Zs),mult(D)
    geometry={"T1":wire(T(one)),"T2":wire(T(2*one)),"QT_gcd":gcd(Q,T).degree(),
              "Tdisc":wire((2+xi*pi)**2-4*pi),
              "Znorm":wire(cross(*zrows)),"Dnorm":wire(cross(*drows)),
              "ell-den":wire(Phi),"actual ell pole if realized":Phi==zero}
    rows=zrows+drows
    rhs=vals(x)+vals(J)
    piv=next(((i,j) for i,j in combinations(range(4),2) if cross(rows[i],rows[j])!=zero),None)
    if piv is None:
        ra=int(any(a!=zero for row in rows for a in row))
        m=[row+[rhs[i]] for i,row in enumerate(rows)]
        aug=max((rank2([m[i][k] for k in J],[m[j][k] for k in J],zero)
                 for i,j in combinations(range(4),2) for J in combinations(range(3),2)),default=0)
        return {"factor":factor,"geometry":geometry,"head-rank":ra,"head-aug-rank":aug,
                "status":"OPEN stacked safe head has no unit minor"}
    eta_cf=env["solve"]([rows[i] for i in piv],[rhs[i] for i in piv],one)
    need(eta_cf is not None,"stacked safe head pivot did not solve")
    eta=R.from_dict({(i,):a for i,a in enumerate(eta_cf) if a!=zero})
    need((Zs*eta-x)%T==(D*eta-J)%T==0,"stacked true head compatibility")
    V=(f+(x-1)*Q*eta)%T
    wh=x*x*(x-1)*(3*x-7)/3
    WV=(14-3*x*x-3*x)/12
    need((D*V-N)%T==0 and (P-m*V-wh-(V-f)*WV)%T==0,
         "true old head/marker agreement")

    L1,L2=-3*x/2,x-2
    C1=15*one/2+3*(4-e)/q2
    R1=(x-1)*(-3*(3*x-1)/2+(Q*C1-3*(x+2-e))/q2)/3
    R2=(x-1)*(3*x-7+Q/q2)/3
    F1=x*x*(3-(x-2)*C1)/(3*q2)
    F2=f/(3*q2)
    assert f*R1+L1*wh==(x-1)*Q*F1 and f*R2+L2*wh==(x-1)*Q*F2
    w0,w1,w2=[vals(w) for w in (V*(eta+4/q2),F1+eta*(R1+L1*WV),F2+eta*(R2+L2*WV))]
    olddet=cross(w1,w2)
    ra=rank2(w1,w2,zero)
    aug=max(rank2(v,w,zero) for v,w in combinations((w0,w1,w2),2))
    ret={"factor":factor,"geometry":geometry,"ell-den":wire(Phi),"old-rank":ra,"aug-rank":aug,
         "eta-minor":list(piv),"eta-det":wire(cross(rows[piv[0]],rows[piv[1]])),
         "old-det":wire(olddet),"rhs":[wire(v) for v in w0],
         "col1":[wire(v) for v in w1],"col2":[wire(v) for v in w2]}
    if ra<2:
        ret["status"]="OPEN further old coefficient valuation needed" if aug>ra else "OPEN old rank drop"
        return ret
    v=env["solve"]([[w1[i],w2[i]] for i in range(2)],w0,one)
    need(v is not None and all(v[0]*w1[i]+v[1]*w2[i]==w0[i] for i in range(2)),"old Cramer solve")
    ret.update({"k":wire(v[0]),"u":wire(v[1]),"status":"PAID old squares; tenth not tested"})
    if factor=="1501":
        # Two evaluated compensated rows, as opposed to the coefficient-basis minor.
        def val(c,x0):
            return c[0]+c[1]*x0
        assert tuple(tuple(int(wire(val(c,K(x0))) or "0",16) if val(c,K(x0))!=zero else 0
                      for c in (w1,w2,w0)) for x0 in (1,26))==((3,18,2),(23,6,5))
        assert v==[K(27),K(60)]
    return ret

def main():
    env=inputs()
    count=0
    for f in CASES:
        try:
            out=check(env,f)
        except Open as e:
            out={"factor":f,"status":"OPEN "+str(e)}
        count += (len(bytes.fromhex(f))-1)*int(out["status"].startswith("PAID"))
        print(json.dumps(out,sort_keys=True,separators=(",",":")),flush=True)
    print("original compensated old rank paid of eight geometric roots",count,flush=True)
    print("No tenth test or exclusion; ell poles reported only",flush=True)

if __name__=="__main__":
    main()
