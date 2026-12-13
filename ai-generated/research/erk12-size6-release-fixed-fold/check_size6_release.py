#!/usr/bin/env python3
"""Held fixed 20->13 ERK12 first size-six release sign gate, no tableau search."""
import argparse
from fractions import Fraction
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
import re

BASE="ai-generated/research/"
AUX="erk12-current-upper20-accuracy-stability"
ENC=AUX+"/tableau-enclosures.json"
PIN={
    ENC:"dac5a94ae16c9c8e6fc9ef8d46d6cccc0cb649c9d332797d2ab1bcd2c7655ac6",
    AUX+"/interval_profile.py":"d1178ca32aef62de43fbee124609bff4c472c4be79727748ac65ab46f0f4cd42",
    AUX+"/README.md":"4c3ec3156988e570a8ec6f4ee5b39763fbf153d17a2955df4599d9f244e8095b",
    "erk12-f9-offmesh-interleaved-repeat-twelve/README.md":"cd3eb15c1a0657a4d1cdbaf9604eb973f8a9a3d0416ccf83a27791e36721c9b3",
    "erk12-twenty-fixed-fold-limits/README.md":"d50c887ba34e6de1dc3f7040ca6c86c405dbb86e40c51a012b91c5aafe169e91",
    "erk12-ordinary20-compensated-pair-affine/README.md":"07f6b2b7eff0a3c2ea89995d2af9d660f4d0de0d06cefb572a19b5da509111ce",
    "erk12-ordinary20-fold13-profile-preserving-veto/README.md":"9140c60436c5d7be113ecae8ceb7aee33218db59c2d3a9548d2a9e67350dcda8",
}
PREC=768
SCALE=1<<PREC
COUNTS={"rounded_pairs":0,"add":0,"sub":0,"scale":0,"mul":0,"square":0,
        "divide":0,"sqrt":0,"intersect":0}
MAXBITS=0


def need(p,label):
    if not p:
        raise ArithmeticError(label)


def step(name):
    COUNTS[name]+=1
    need(sum(COUNTS.values())<=1024,"interval operation cap")
    need(COUNTS["rounded_pairs"]<=170 and COUNTS["divide"]<=28 and COUNTS["sqrt"]<=1,
         "separate read/division/sqrt cap")


def wide(*ints):
    global MAXBITS
    for i in ints:
        MAXBITS=max(MAXBITS,abs(i).bit_length())
    need(MAXBITS<=4096,"integer register cap")


def ceildiv(p,q):
    need(q>0,"ceil denominator")
    return -((-p)//q)


class I:
    """Endpoints are outward exact integers times 2^-PREC."""
    __slots__=("lo","hi")

    def __init__(self,lo,hi):
        need(lo<=hi,"inverted interval")
        self.lo,self.hi=lo,hi
        wide(lo,hi)

    def __add__(self,o):
        step("add")
        return I(self.lo+o.lo,self.hi+o.hi)

    def __sub__(self,o):
        step("sub")
        return I(self.lo-o.hi,self.hi-o.lo)

    def by(self,k):
        step("scale")
        p,q=self.lo*k,self.hi*k
        return I(min(p,q),max(p,q))

    def __mul__(self,o):
        step("mul")
        r=[a*b for a in (self.lo,self.hi) for b in (o.lo,o.hi)]
        wide(*r)
        return I(min(r)//SCALE,ceildiv(max(r),SCALE))

    def sq(self):
        step("square")
        a,b=self.lo**2,self.hi**2
        wide(a,b)
        lower=0 if self.lo<=0<=self.hi else min(a,b)
        return I(lower//SCALE,ceildiv(max(a,b),SCALE))

    def __truediv__(self,o):
        step("divide")
        need(o.unit(),"interval denominator not separated from zero")
        r=[]
        for a in (self.lo,self.hi):
            n=a*SCALE
            wide(n)
            r.extend(Fraction(n,b) for b in (o.lo,o.hi))
        a,b=min(r),max(r)
        return I(a.numerator//a.denominator,ceildiv(b.numerator,b.denominator))

    def intersect(self,o):
        step("intersect")
        return I(max(self.lo,o.lo),min(self.hi,o.hi))

    def sqrt(self):
        step("sqrt")
        need(self.lo>=0,"square root lower guard")
        a,b=self.lo*SCALE,self.hi*SCALE
        wide(a,b)
        p,q=isqrt(a),isqrt(b)
        upper=q+int(q*q!=b)
        return I(p,upper)

    def unit(self):
        return self.hi<0 or self.lo>0

    def zero(self):
        return self.lo==self.hi==0

    def enc(self):
        return [hex(self.lo),hex(self.hi)]


ZERO,ONE=I(0,0),I(SCALE,SCALE)
RAT=re.compile(r"-?[0-9]+(?:/[1-9][0-9]*)?\Z")


def rat(s):
    need(isinstance(s,str) and len(s)<=1300 and RAT.fullmatch(s),"rational endpoint encoding")
    x=Fraction(s)
    need(max(abs(x.numerator).bit_length(),x.denominator.bit_length())<=2048,
         "archive rational endpoint bit cap")
    return x


def read_pair(p):
    step("rounded_pairs")
    need(isinstance(p,list) and len(p)==2,"endpoint pair")
    a,b=map(rat,p)
    need(a<=b,"archive endpoint order")
    x,y=a.numerator*SCALE,b.numerator*SCALE
    wide(x,y)
    return I(x//a.denominator,ceildiv(y,b.denominator))


def authenticate(repo):
    src=None
    for short,h in PIN.items():
        p=repo/BASE/short
        need(0<p.stat().st_size<=262144,"pinned input byte cap: "+short)
        data=p.read_bytes()
        need(sha256(data).hexdigest()==h,"pinned source mismatch: "+short)
        if short==ENC:
            src=json.loads(data)
    need(src is not None,"missing enclosure source")
    return src


def hull(z):
    A,b=z["A"],z["b"]
    need(z["stageCount"]==20 and z["order"]==12 and len(A)==len(b)==20
         and all(len(row)==i for i,row in enumerate(A)),"fixed original 20/12 strict shape")
    # Only actual suffix clocks and weights; no stage reconstruction.
    c={i:sum_interval(read_pair(x) for x in A[i-1]) for i in range(10,21)}
    w={i:read_pair(b[i-1]) for i in range(10,21)}
    # These clock equalities are exact in the pinned fixed-fold theorem.
    # The intersection is a conservative read, not a proof from overlap.
    c[13]=c[13].intersect(c[20])
    c[16]=c[16].intersect(c[17])
    w[13]=w[13]+w[20]
    eta_num=w[16]*w[17]
    need(w[16].unit() and w[17].unit(),"live repeated rows' ordinary weights")
    w[16]=w[16]+w[17]
    grp=[i for i in range(10,20) if i!=17]
    need(len(grp)==9 and all(w[i].unit() for i in grp),"nine nonzero pooled masses")
    omega={i:ONE for i in grp}
    for j,i in enumerate(grp):
        for k in grp[j+1:]:
            d=c[i]-c[k]
            need(d.unit(),"distinct original suffix clock groups")
            omega[i]=omega[i]*d
            omega[k]=omega[k]*d.by(-1)
    return c,w,grp,omega,eta_num/w[16]


def sum_interval(values):
    a=ZERO
    for x in values:
        a=a+x
    return a


def forms(c,w,grp,omega):
    s0,s1,qd=([ZERO,ZERO,ZERO] for _ in range(3))
    star=c[16]
    for i in grp:
        d=c[i]
        mass=ONE/(w[i]*omega[i].sq())
        v=[mass,mass*d,mass*d.sq()]
        for k in range(3):
            s0[k]=s0[k]+v[k]
            s1[k]=s1[k]+d*v[k]
            qd[k]=qd[k]+(d-star)*v[k]
    # Two algebraic readings of Q1-c_*Q0 on the p-coordinates.
    q=[qd[k].intersect(s1[k]-star*s0[k]) for k in range(3)]
    return s0,s1,q


def bil(T,u,v):
    return (T[0].by(u[0]*v[0])+T[1].by(u[0]*v[1]+u[1]*v[0])
            +T[2].by(u[1]*v[1]))


def enc3(T):
    return [x.enc() for x in T]


def test_projective(q,s0,eta):
    D=[x.by(-1)/eta for x in s0] # Delta^2 form
    if all(x.zero() for x in q):
        det=D[0]*D[2]-D[1].sq()
        if D[0].hi<0 and det.lo>0:
            status="NO_NONZERO_RELEASE"
        elif D[0].lo>=0 or D[2].lo>=0 or det.hi<=0:
            status="REAL_NECESSARY_RAY_EXISTS"
        else:
            status="INCONCLUSIVE"
        return {"status":status,"scope_detail":"q identically zero, sign of Delta^2 form",
                "delta_square_matrix":enc3(D),"delta_square_form_determinant":det.enc()}
    for e,f in (((0,1),(1,0)),((1,0),(0,1)),((1,1),(1,0))):
        a2=bil(q,e,e)
        if a2.unit():
            break
    else:
        return {"status":"INCONCLUSIVE","scope_detail":"no certified nonisotropic projective chart"}
    a0,a1=bil(q,f,f),bil(q,f,e)
    disc=(a1.sq()-a0*a2).intersect(q[1].sq()-q[0]*q[2])
    info={"chart_f":list(f),"chart_e":list(e),"chart":"p = f + u e; entries are constant/linear",
          "chart_q":enc3((a0,a1,a2)),"discriminant":disc.enc()}
    if disc.hi<0:
        return dict(info,status="NO_NONZERO_RELEASE",branches=[],certain_rays=0,unresolved_branches=0)
    if disc.lo>0:
        root=disc.sqrt()
        nums=(a1.by(-1)-root,a1.by(-1)+root)
    elif disc.zero():
        nums=(a1.by(-1),)
    else:
        return dict(info,status="INCONCLUSIVE",scope_detail="discriminant sign/zero unseparated")
    rows=[]
    yes,unknown=0,0
    d0,d1,d2=bil(D,f,f),bil(D,f,e),bil(D,e,e)
    for n in nums:
        u=n/a2
        delta=d0+d1.by(2)*u+d2*u.sq()
        if delta.hi<0:
            label="NEGATIVE",0
        elif delta.lo>0:
            label="POSITIVE",2
        elif delta.zero():
            label="EXACT_ZERO",1
        else:
            label="UNSEPARATED",None
        yes+=label[1] or 0
        unknown+=int(label[1] is None)
        rows.append({"u_enclosure":u.enc(),"delta_square_enclosure":delta.enc(),
                     "delta_square_status":label[0],"certain_rays":label[1]})
    status="REAL_NECESSARY_RAY_EXISTS" if yes else ("INCONCLUSIVE" if unknown else "NO_NONZERO_RELEASE")
    return dict(info,status=status,branches=rows,certain_rays=yes,unresolved_branches=unknown)


def main():
    p=argparse.ArgumentParser()
    p.add_argument("--repo",type=Path,required=True)
    args=p.parse_args()
    z=authenticate(args.repo)
    c,w,grp,omega,eta=hull(z)
    s0,s1,q=forms(c,w,grp,omega)
    result=test_projective(q,s0,eta)
    receipt=dict(scope="ERK12 fixed 20->13 lump, frozen b,c and nine-row prefix, one size-five donor direction",
                 interpretation="necessary real ray only; no suffix B solve, tableau, or stage-bound claim",
                 endpoint_format="hex endpoints, scaled by 2^-768",
                 scalar_groups=[dict(rep=i,clock=c[i].enc(),weight=w[i].enc(),
                                     nodal_derivative=omega[i].enc()) for i in grp],
                 repeated_group=16, Q0=dict(p_block=enc3(s0),Delta_square=eta.enc()),
                 Q1=dict(p_block=enc3(s1),Delta_square=(eta*c[16]).enc()),pencil_difference=enc3(q),
                 projective_gate=result, operations=COUNTS, maximum_register_bits=MAXBITS,
                 source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),inputs=PIN)
    result=json.dumps(receipt,sort_keys=True,separators=(",",":"))
    need(len(result)<=32768,"receipt byte cap")
    print(result)


if __name__=="__main__":
    main()
