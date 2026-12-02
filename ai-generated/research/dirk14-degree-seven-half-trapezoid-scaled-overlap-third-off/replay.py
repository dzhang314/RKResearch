#!/usr/bin/env python3
"""Actual third-off row and its scalar hull, over a different scaled real old branch."""
from functools import lru_cache
from hashlib import sha256
from importlib.util import spec_from_file_location,module_from_spec
from math import prod
from pathlib import Path
from sympy import Rational as Q
from algebra import scalar_rows, t as sym_clock

root=Path(__file__).resolve().parents[1]
base=root/"dirk14-degree-seven-half-trapezoid-scaled-jacobi-overlap"
assert sha256((base/"SHA256SUMS").read_bytes()).hexdigest()==(
    "b4cdaf720b9b1e6089d104305922fea0e02aebd28e170d121f454fce714ec4fa"
)
spec=spec_from_file_location("proper",base/"replay.py")
old=module_from_spec(spec)
spec.loader.exec_module(old)
B,nz,dot,ev,hull,integ,solve,bracket,contains,O,Z=(
    getattr(old,k)for k in ("B","nz","dot","ev","hull","integ","solve","bracket","contains","O","Z")
)


def fixture():
    a=scalar_rows()
    print("Exact genuine third-off shared and mark factor; unique regular separated clock 6/7 and height ratio 216.",flush=True)
    s=old.scaled_old(1,(Q(37,50),Q(3,4)))
    ox=s["ox"][:4]
    C4=hull(ox)
    q,r,z,t=(B(a[k])for k in ("q","r","s","u"))
    sg,tg=B(a["g_s"]),B(a["g_u"])
    mm=[integ(C4,j+1)for j in range(10)]
    H=hull([r,z,t])
    P=[[dot(H,mm[j+i:j+i+4])for j in range(5)]for i in (0,1)]
    Lr,Lz,Lt=(hull(v)for v in ([z,t],[r,t],[r,z]))
    for val,h,L in ((z,sg,Lz),(t,tg,Lt)):
        b=[p*h*r-u*val for p,u in zip(L,Lr)]
        P.append([dot(b,mm[j:j+3])for j in range(5)])
    R4=solve([p[:4]for p in P],[-p[-1]for p in P])+[O]
    xs=[bracket(lambda x:ev(R4,x),Q(a),Q(b),92)for a,b in [
        ("0.0659","0.0660"),("0.6132","0.6133"),("0.8253","0.8254"),("0.8732","0.8734")
    ]]
    v=xs[1]
    ox=ox+[v]
    cx=O-v
    oc,h0,g0,A=[s[k][:11]for k in ("oc","h","g","rows")]
    for c in oc:nz(cx-c)
    oc.append(cx);h0.append(Z);g0.append(Z)
    cp=lambda j:[y**j for y in oc]
    hp=lambda j:[y**j*h for y,h in zip(oc,h0)]
    oldinputs=[cp(j)for j in range(7)]+[hp(0),hp(1),hp(2),g0,hp(3)]
    A.append(solve(oldinputs,[cx**(j+1)/(j+1)for j in range(7)]+[Z]*4+[s["S"](v)]))
    contains(dot(A[-1],cp(6)),cx**7/7)
    contains(dot(A[-1],hp(3)),s["S"](v))
    oldcols=[cp(j)for j in range(8)]+[hp(0),hp(1),hp(2),g0]
    dd=solve([list(row)for row in zip(*oldcols)],hp(3))[:8]
    nz(dd[-1])
    pure=(0,7,9,10,11)

    @lru_cache(None)
    def phi(T):
        if not T:return [O]*12
        return [prod(z,start=O)for z in zip(*([dot(row,phi(C))for row in A]for C in T))]
    count=0
    for j in range(1,9):
        for T0 in old.old.prior.trees(j):
            v0=phi(T0)
            for i in pure if j<=7 else (0,7):
                contains(v0[i],oc[i]**(j-1)/(old.old.prior.den(T0)//j))
            count+=1
    assert count==200

    proper=[r,z,t]+[xs[i]for i in (0,2,3)]
    sites=ox+[Z]+proper
    ms=[]
    for i,u in enumerate(sites):
        for p in sites[:i]:nz(u-p)
        L=hull(sites[:i]+sites[i+1:])
        ms.append(nz(integ(L)/nz(ev(L,u))))
    for j in range(14):contains(dot(ms,[u**j for u in sites]),O/(j+1))
    X=[Z,q]+proper
    w=[ms[5],ms[0]/2]+ms[6:]
    oldw=[ms[0]/2]+ms[1:5]
    B5=hull(ox)
    theta=[Z,Z]+[O/(nz(ev(B5,x))*prod(nz(x-y)for j,y in enumerate(proper) if i!=j))
                  for i,x in enumerate(proper)]
    gv=[g/wt for g,wt in zip(theta,w)]
    h_r=nz(gv[2])
    h_rat=[x/h_r for x in gv]
    contains(h_rat[3],sg);contains(h_rat[4],tg)

    L=[[Z],[q/2,q/2]]
    read=lambda n,b:solve([[x**j for x in X[:n+1]]for j in range(n+1)],b)
    L.append(read(2,[r,r*r/2,r**3/3]))
    D3=B(a["D3"])
    L.append(read(3,[z,z*z/2,z**3/3,z**4/4+D3*h_rat[3]]))
    K4=B(a['K4'].subs(sym_clock,Q(6,7)))
    L.append(read(4,[t,t*t/2,t**3/3,t**4/4+D3*h_rat[4],t**5/5+K4*h_rat[4]]))
    for i,formula in ((2,a["A_r"]),(3,a["A_s"]),(4,a["A_u"])):
        for x,y in zip(L[i],map(B,formula)):contains(x,y)
        contains(L[i][1],B(a["col"])*h_rat[i])
        contains(dot(L[i],h_rat),h_rat[i]*B(a["R0"].subs(sym_clock,a["u"] if i==4 else (a["r"] if i==2 else a["s"]))))
    nz(w[1]*q**3/6)
    print("Four real simple split-hull roots, twelve measured labels with literal degree-thirteen scalar attachment.",flush=True)
    print("Actual scaled row 12, 200 original old profiles, and five causal reverse rows including the true third off P4 and both marks.",flush=True)
    return locals()


if __name__=="__main__":
    fixture()
