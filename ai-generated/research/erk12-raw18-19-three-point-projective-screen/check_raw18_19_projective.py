#!/usr/bin/env python3
"""Held three-point exact ERK12 raw18/19 quadrature/resultant pilot."""
import argparse
from functools import lru_cache
from hashlib import sha256
from itertools import permutations
import json
from math import isqrt
from pathlib import Path
import re

BASE = "ai-generated/research/"
OLD = "erk12-size6-release-fixed-fold/receipt.json"
HOLD = "erk12-size6-release-unary-first-level-hankel/receipt.json"
PIN = {
    OLD: "d60acd30aa1b74824dc347da7148cef2eb1e9ba713874ff9c87bfd6f6e09eeb6",
    HOLD: "29f68fbfa54123fe16e9ac29326161de456c21366cfa160b8ba6c3fbf56d1965",
    "erk12-two-moved-clocks-quadrature-screen/README.md": "214235f4eb501bf46f97aa761a6c3c6ac10d380f7ae1883c27c69c8f83445885",
    "erk12-fixed-clock-stacked-size6-release-veto/README.md": "cbdce5352af18fec60d5ef28e0ce7d6832516d8ec35c58a59e2efc3e4b6ca209",
    "erk12-size6-release-unary-first-level-hankel/README.md": "50f635086f1dd774b6cfaf058d0a1209071181fd4fa6e683e5857ec153e271ed",
    "erk12-f9-offmesh-interleaved-repeat-twelve/README.md": "cd3eb15c1a0657a4d1cdbaf9604eb973f8a9a3d0416ccf83a27791e36721c9b3",
    "erk12-f9-offmesh-interleaved-repeat-twelve/physical.py": "5d5c30c2ae8337e0c6de56d09ca495fb4548d75d2157cffb8b57ba8143f6367e",
}
CORE = 768
S = 1 << CORE
CAPS = {"input_file_bytes": 65536, "receipt_bytes": 65536, "ops": 25000,
        "divide": 650, "sqrt": 16, "bits": 4096, "point_reads": 3,
        "guard_cells": 8, "external_wall_seconds": 30, "external_memory_mib": 256}
COUNT = {k: 0 for k in ("read", "add", "sub", "scale", "mul", "square", "divide", "sqrt", "meet", "hull")}
PEAK, OPS, NPOINT, NCELL = CORE+1, 0, 0, 0
REPS = (10,11,12,13,14,15,16,18,19)
NODES = (1,9)+REPS
D, E, STAR = 18,19,16
HEX = re.compile(r"-?0x[0-9a-f]+\Z")

class Guard(Exception):
    pass

def need(ok, label):
    if not ok:
        raise ArithmeticError(label)

def guard(ok, label):
    if not ok:
        raise Guard(label)

def op(k):
    global OPS
    OPS += 1
    COUNT[k] += 1
    need(OPS <= CAPS["ops"] and COUNT["divide"] <= CAPS["divide"] and
         COUNT["sqrt"] <= CAPS["sqrt"], "interval operation cap")

def bits(*num):
    global PEAK
    PEAK = max(PEAK, *(abs(n).bit_length() for n in num))
    need(PEAK <= CAPS["bits"], "integer register cap")

class I:
    __slots__ = ("lo","hi")
    def __init__(self, lo, hi):
        need(lo <= hi, "inconsistent exact enclosure")
        bits(lo, hi)
        self.lo, self.hi = lo, hi

    def __add__(self, y):
        op("add")
        return I(self.lo+y.lo,self.hi+y.hi)

    def __sub__(self, y):
        op("sub")
        return I(self.lo-y.hi,self.hi-y.lo)

    def by(self, n):
        op("scale")
        x,y = self.lo*n,self.hi*n
        return I(min(x,y),max(x,y))

    def __mul__(self, y):
        op("mul")
        p = [a*b for a in (self.lo,self.hi) for b in (y.lo,y.hi)]
        bits(*p)
        return I(min(p)//S,-((-max(p))//S))

    def sq(self):
        op("square")
        p,q = self.lo*self.lo,self.hi*self.hi
        bits(p,q)
        return I((0 if self.lo <= 0 <= self.hi else min(p,q))//S,-((-max(p,q))//S))

    def __truediv__(self, y):
        need(y.sign() != 0,"unguarded interval division")
        op("divide")
        a = [x*S for x in (self.lo,self.hi)]
        bits(*a)
        b = (y.lo,y.hi)
        return I(min(x//d for x in a for d in b),max(-((-x)//d) for x in a for d in b))

    def sqrt(self):
        op("sqrt")
        need(self.lo >= 0,"unguarded interval root")
        a,b = self.lo*S,self.hi*S
        bits(a,b)
        p,q = isqrt(a),isqrt(b)
        n = q*q
        bits(n)
        return I(p,q+int(n!=b))

    def meet(self, y):
        op("meet")
        return I(max(self.lo,y.lo),min(self.hi,y.hi))

    def sign(self):
        return int(self.lo>0)-int(self.hi<0)

    def zero(self):
        return self.lo==self.hi==0

    def enc(self):
        return [hex(self.lo),hex(self.hi)]

Z,O,A,RHO = I(0,0),I(S,S),I(S//4,S//4),I(S//2,S//2)

def fixed(n,d=1):
    need(d>0 and S%d==0,"non-dyadic fixed input")
    x=n*(S//d)
    return I(x,x)

def unit(x,label):
    guard(x.sign()!=0,label+(": exact zero" if x.zero() else ": includes zero"))
    return x

def read(x):
    need(isinstance(x,list) and len(x)==2 and all(isinstance(v,str) and len(v)<=260
         and HEX.fullmatch(v) for v in x),"archived endpoint shape")
    op("read")
    return I(*(int(v,16) for v in x))

def isum(xs):
    t=Z
    for x in xs:
        t=t+x
    return t

def iprod(xs):
    t=O
    for x in xs:
        t=t*x
    return t

def authenticated(repo):
    data={}
    for path,h in PIN.items():
        p=repo/BASE/path
        need(0<p.stat().st_size<=CAPS["input_file_bytes"],"pinned byte cap: "+path)
        b=p.read_bytes()
        need(len(b)<=CAPS["input_file_bytes"] and sha256(b).hexdigest()==h,"pinned bytes: "+path)
        if path in (OLD,HOLD):
            data[path]=json.loads(b)
    return data

def derivative(c):
    ans={k:O for k in NODES}
    for i,k in enumerate(NODES):
        for j in NODES[i+1:]:
            x=unit(c[k]-c[j],f"sites {k}/{j} collide")
            ans[k]=ans[k]*x
            ans[j]=ans[j]*x.by(-1)
    return ans

def ingress(data):
    j,h = data[OLD],data[HOLD]
    need(j["endpoint_format"]=="hex endpoints, scaled by 2^-768" and j["repeated_group"]==STAR,
         "old endpoint coordinates")
    q=j["projective_gate"]
    need(q["chart_f"]==[1,0] and q["chart_e"]==[0,1] and q["status"]=="NO_NONZERO_RELEASE" and
         len(q["branches"])==2 and all(x["delta_square_status"]=="NEGATIVE" for x in q["branches"]),
         "old projective receipt")
    old=[read(x["determinant"]) for x in h["result_by_ray"]]
    need(h["endpoint_scale"]=="2^-768" and len(old)==2 and all(x.lo>0 for x in old) and
         all(x["status"]=="EXCLUDED_BY_UNARY_FIRST_LEVEL" for x in h["result_by_ray"]),
         "old independent Hankel signs")
    groups=j["scalar_groups"]
    need(tuple(x["rep"] for x in groups)==REPS,"original physical group order")
    c={1:Z,9:A,**{x["rep"]:read(x["clock"]) for x in groups}}
    w={x["rep"]:read(x["weight"]) for x in groups}
    w[9]=(RHO-isum(w[k]*c[k] for k in REPS))/A
    w[1]=O-isum(w[k] for k in (9,)+REPS)
    c[13]=c[13].meet(O)  # exact original raw13/20 clock from the pinned contact fold
    for k in NODES:
        unit(w[k],f"old live mass {k}")
    need(w[STAR].lo>0,"old positive repeat mass")
    der=derivative(c)
    for row in groups:
        k=row["rep"]
        der[k]=der[k].meet(c[k]*(c[k]-A)*read(row["nodal_derivative"]))
    g={k:w[k]*der[k] for k in NODES}
    gd,ge=g[D],g[E]
    d,e=c[D],c[E]
    if not (gd.sign()!=0 and gd.sign()==ge.sign() and (d-e).lo>0 and (e-A).lo>0 and (O-d).lo>0):
        raise Guard("old movement orientation or sign unseparated")
    fixedsites={k:c[k] for k in NODES if k not in (D,E)}
    fixedsites[0]=RHO  # the unweighted decoder contact, also a screen boundary
    for k,x in fixedsites.items():
        guard(k==13 or (d-x).lo>0,f"raw18 upper wall not proved at site {k}")
        guard(k==9 or (A-x).lo>0 or (x-e).lo>0,f"raw19 lower wall not proved at site {k}")
    gde=(gd-ge)/unit(d-e,"old mover separation")
    hd={}
    he={}
    hde={}
    for k in NODES:
        if k in (D,E):
            continue
        hd[k]=(g[k]-gd)/unit(c[k]-d,f"old divided diff {k}/{D}")
        he[k]=(g[k]-ge)/unit(c[k]-e,f"old divided diff {k}/{E}")
        hde[k]=(hd[k]-he[k])/unit(d-e,"old second divided diff")
    deltad=O-d
    hlow=e-A
    wall=gd+hlow*gde
    deltae=None
    if wall.sign()==ge.sign():
        deltae=hlow*ge/unit(wall,"raw19 lower-wall denominator")
        guard(deltae.lo>0,"positive raw19 lower wall not separated")
        op("hull")
        geo=I(min(deltad.lo,deltae.lo),min(deltad.hi,deltae.hi))
    elif wall.zero() or wall.sign()!=0:
        geo=deltad  # checked zero/opposite sign gives no positive raw19 wall
    else:
        raise Guard("raw19 geometric wall denominator unseparated")
    guard(geo.lo>0,"positive geometric arc not separated")
    info={"d":d.enc(),"e":e.enc(),"A_d":gd.enc(),"A_e":ge.enc(),"A_de":gde.enc(),
          "delta_at_raw18_upper":deltad.enc(),"delta_at_raw19_lower":None if deltae is None else deltae.enc(),
          "delta_geo":geo.enc(),"no_positive_pole_before_wall":True}
    return (c,w,g,gde,hd,he,hde,geo),info

def refit(base, f, cross):
    c,w,g,gde,hd,he,hde,geo=base
    dd=f*geo
    den=unit(g[E]-dd*gde,"two-mover pole")
    ee=(dd*g[D]).by(-1)/den
    new={**c,D:c[D]+dd,E:c[E]+ee}
    der=derivative(new)
    dg=dd*ee
    ng={D:g[D]-ee*gde,E:g[E]-dd*gde}
    for k in NODES:
        if k not in (D,E):
            ng[k]=g[k]-dd*hd[k]-ee*he[k]+dg*hde[k]
    if cross:
        for k in NODES:
            # Re-read g'_k = integral of the unnormalised degree-ten cardinal
            # on the old support. All omitted old evaluations are exactly zero.
            work=(D,E) if k in (D,E) else (k,D,E)
            check=isum(w[j]*iprod(c[j]-new[l] for l in NODES if l!=k) for j in work)
            ng[k]=ng[k].meet(check)
    nw={k:ng[k]/unit(der[k],f"new full node derivative {k}") for k in NODES}
    for k in NODES:
        unit(nw[k],f"new live mass {k}")
    guard(nw[STAR].lo>0,"new positive repeat mass not separated")
    unit(O-new[E],"last singleton reference coordinate")
    omega={}
    kernel={}
    for k in REPS:
        x=new[k]
        first=unit(x*(x-A),f"suffix node/weighted contacts {k}")
        kernel[k]=unit(first*(x-RHO),f"suffix node/all decoder contacts {k}")
        omega[k]=der[k]/first
    tube={"delta":dd.enc(),"epsilon":ee.enc(),"pole_den":den.enc(),
          "moving_masses":{str(k):nw[k].enc() for k in (D,E)},
          "repeat_mass":nw[STAR].enc(),"eta_at_half":(nw[STAR]*A).enc(),
          "last_reference":(nw[E]*(O-new[E])).enc(),"mass_signs":{str(k):nw[k].sign() for k in NODES}}
    return new,nw,omega,kernel,tube

def moments(c,w,omega,kernel):
    s0=[Z]*3
    q=[Z]*3
    m=[Z]*6
    for k in REPS:
        x=c[k]
        b=O/unit(w[k]*omega[k].sq(),f"moment denominator {k}")
        for j,v in enumerate((b,b*x,b*x.sq())):
            s0[j]=s0[j]+v
        if k==STAR:
            continue
        d=unit(x-c[STAR],f"repeat/singleton separation {k}")
        q0=d*b
        for j,v in enumerate((q0,q0*x,q0*x.sq())):
            q[j]=q[j]+v
        h0=q0/kernel[k]
        for j in range(6):
            m[j]=m[j]+h0
            if j<5:
                h0=h0*x
    for j in range(3):
        q[j]=q[j].meet(m[j+3]-(A+RHO)*m[j+2]+(A*RHO)*m[j+1])
    return q,s0,m

def pmul(a,b):
    c=[Z]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]=c[i+j]+x*y
    return c

def psub(a,b):
    return [x-y for x,y in zip(a,b,strict=True)]

def padd(a,b):
    return [x+y for x,y in zip(a,b,strict=True)]

def hpoly(m):
    a,b,c,d,e=[m[i:i+2] for i in range(5)]
    return padd(psub(pmul(a,psub(pmul(c,e),pmul(d,d))),
                     pmul(b,psub(pmul(b,e),pmul(c,d)))),
                pmul(c,psub(pmul(b,d),pmul(c,c))))

def resultant(q,h):
    q=[q[0],q[1].by(2),q[2]]
    cols=[(q,j) for j in range(3)]+[(h,j) for j in range(2)]
    mat=[[p[i-j] if 0<=i-j<len(p) else Z for p,j in cols] for i in range(5)]
    @lru_cache(None)
    def expand(i,cols):
        if not cols:
            return O
        a=Z
        for k,j in enumerate(cols):
            if not mat[i][j].zero():
                t=mat[i][j]*expand(i+1,cols[:k]+cols[k+1:])
                a=a-t if k%2 else a+t
        return a
    r=expand(0,tuple(range(5)))
    s=Z
    for p in permutations(range(5)):
        t=[mat[i][j] for i,j in enumerate(p)]
        if any(x.zero() for x in t):
            continue
        u=iprod(t)
        odd=sum(p[i]>p[j] for i in range(5) for j in range(i+1,5))%2
        s=s-u if odd else s+u
    return r.meet(s)

def bil(q,f,e):
    return q[0].by(f[0]*e[0])+q[1].by(f[0]*e[1]+f[1]*e[0])+q[2].by(f[1]*e[1])

def hvalue(h,f,e,u):
    x=fixed(f[0])+u.by(e[0])
    y=fixed(f[1])+u.by(e[1])
    x2,y2=x.sq(),y.sq()
    return h[0]*x2*x+h[1]*x2*y+h[2]*x*y2+h[3]*y2*y

def real_report(q,s0,h):
    disc=q[1].sq()-q[0]*q[2]
    info={"discriminant":disc.enc(),"all_real_Q_zeros_have_S0_le_zero":False}
    if all(x.zero() for x in q):
        semidefinite=(s0[0].hi<=0 and s0[2].hi<=0 and (s0[0]*s0[2]-s0[1].sq()).lo>=0)
        return dict(info,status="Q_IDENTICALLY_ZERO",common_real_projective_zero_by_odd_H=True,
                    all_real_Q_zeros_have_S0_le_zero=semidefinite)
    if disc.hi<0:
        return dict(info,status="NO_REAL_Q_ROOT")
    for f,e in (((1,0),(0,1)),((0,1),(1,0)),((1,0),(1,1)),((1,0),(1,-1))):
        a=bil(q,e,e)
        if a.sign()!=0:
            break
    else:
        return dict(info,status="PROJECTIVE_CHART_UNSEPARATED")
    b,c=bil(q,f,e),bil(q,f,f)
    disc=disc.meet(b.sq()-c*a)
    info["discriminant"]=disc.enc()
    if disc.hi<0:
        return dict(info,status="NO_REAL_Q_ROOT")
    if disc.lo>0:
        sd=disc.sqrt()
        roots=((b.by(-1)-sd)/a,(b.by(-1)+sd)/a)
    elif disc.zero():
        roots=(b.by(-1)/a,)
    else:
        return dict(info,status="Q_DISCRIMINANT_UNSEPARATED")
    r0,r1,r2=bil(s0,f,f),bil(s0,f,e),bil(s0,e,e)
    branches=[]
    for u in roots:
        v=r0+r1.by(2)*u+r2*u.sq()
        z=None if h is None else hvalue(h,f,e,u)
        branches.append({"u":u.enc(),"S0":v.enc(),"S0_le_zero":v.hi<=0,
                         "H":None if z is None else z.enc(),"H_exact_zero":z is not None and z.zero()})
    return dict(info,status="TWO_DISTINCT_REAL_Q_ROOTS" if len(roots)==2 else "ONE_DOUBLE_REAL_Q_ROOT",
                chart_f=f,chart_e=e,branches=branches,
                all_real_Q_zeros_have_S0_le_zero=all(x["S0_le_zero"] for x in branches))

def admits(r):
    return r["status"] in ("Q_IDENTICALLY_ZERO","TWO_DISTINCT_REAL_Q_ROOTS","ONE_DOUBLE_REAL_Q_ROOT") and r["all_real_Q_zeros_have_S0_le_zero"]

def point(base,n):
    global NPOINT
    NPOINT+=1
    need(NPOINT<=CAPS["point_reads"],"fixed point cap")
    z={"parameter_fraction":f"{n}/4"}
    try:
        c,w,om,k,tube=refit(base,fixed(n,4),True)
        q,s0,m=moments(c,w,om,k)
        h=hpoly(m)
        r=resultant(q,h)
        real=real_report(q,s0,h)
    except Guard as err:
        return dict(z,support="OPEN_OR_UNSEPARATED",guard=str(err),resultant_sign=0)
    exact=(r.zero() and admits(real)) or any(
        x["H_exact_zero"] and x["S0_le_zero"] for x in real.get("branches",()))
    return dict(z,support="LIVE_GUARDS_SEPARATED",geometry=tube,real=real,resultant=r.enc(),
                resultant_sign=r.sign(),resultant_exact_zero=r.zero(),
                genuine_real_point_rank_loss_candidate=exact)

def cell(base,lo,hi):
    global NCELL
    NCELL+=1
    need(NCELL<=CAPS["guard_cells"],"fixed guard cell cap")
    op("hull")
    f=I(fixed(lo,32).lo,fixed(hi,32).hi)
    z={"parameter_fraction_interval":[f"{lo}/32",f"{hi}/32"]}
    try:
        c,w,om,k,_=refit(base,f,False)
        q,s0,_=moments(c,w,om,k)
    except Guard as err:
        return dict(z,support="OPEN_OR_UNSEPARATED",guard=str(err),admits=False)
    r=real_report(q,s0,None)
    return dict(z,support="LIVE_GUARDS_SEPARATED",real_status=r["status"],admits=admits(r))

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--repo",required=True,type=Path)
    args=p.parse_args()
    data=authenticated(args.repo)
    info={"scope":"raw18/19 only; three points; nonzero first-size-six mark; half split at positive repeat mass",
          "meaning":"only a necessary scalar/projective rank-loss candidate, never a tableau or an exclusion of a continuum",
          "endpoint_scale":"2^-768","inputs":PIN,"caps":CAPS,
          "checker_sha256":sha256(Path(__file__).read_bytes()).hexdigest()}
    try:
        base,g=ingress(data)
    except Guard as err:
        info.update(status="OLD_GEOMETRY_UNSEPARATED",guard=str(err))
    else:
        pts=[point(base,i) for i in (1,2,3)]
        info.update(geometry=g,points=pts,status="NO_CERTIFIED_SIGN_BRACKET")
        if any(z.get("genuine_real_point_rank_loss_candidate",False) for z in pts):
            info["status"]="REAL_PROJECTIVE_RANK_LOSS_CANDIDATE_AT_POINT"
        found=next(((l,r) for l,r in ((1,2),(2,3),(1,3))
                   if pts[l-1]["resultant_sign"]*pts[r-1]["resultant_sign"]==-1),None)
        if found is not None:
            l,r=found
            checks=[cell(base,8*l+(r-l)*i,8*l+(r-l)*(i+1)) for i in range(8)]
            good=all(x["support"]=="LIVE_GUARDS_SEPARATED" for x in checks)
            real=good and all(x["admits"] for x in checks)
            info["one_bracket"]={"fraction":[f"{l}/4",f"{r}/4"],"cells":checks,
                                 "support_entire_bracket":good,"real_entire_bracket":real}
            if real:
                info["status"]="REAL_PROJECTIVE_RANK_LOSS_CANDIDATE_IN_BRACKET"
            elif info["status"]!="REAL_PROJECTIVE_RANK_LOSS_CANDIDATE_AT_POINT":
                info["status"]=("COMPLEX_PROJECTIVE_ZERO_BRACKET_REAL_UNRESOLVED" if good else
                                "OPPOSITE_SIGNS_SUPPORT_UNRESOLVED")
    info.update(counters=COUNT,total_ops=OPS,maximum_integer_bits=PEAK,points_checked=NPOINT,cells_checked=NCELL)
    out=json.dumps(info,sort_keys=True,separators=(",",":"))
    need(len(out)<=CAPS["receipt_bytes"],"receipt byte cap")
    print(out)

if __name__=="__main__":
    main()
