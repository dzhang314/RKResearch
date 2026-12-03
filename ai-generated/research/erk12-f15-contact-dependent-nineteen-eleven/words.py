"""Literal original rooted covariances and an independent high size-12 failure."""
from math import comb
from itertools import combinations
from sys import path
from reduced import P,dot,val
from physical import build,nz,O,Z,zr
path.insert(0,str(P))
from rooted import density,graft,key,multi,phi_stage,phi_vec,size
path.pop(0)

def run(label,enum,calc):
    A,b,F=build()
    D,hook,old,raw,lam,N,ds,G=F
    E=calc(A)
    def err(t):return dot(b,E(t))-O/density(t)
    def mark(t,j):return sum((-1)**k*comb(j,k)*err(t+((),)*k)for k in range(j+1))
    def decode(t):
        u=E(t)
        p=[dot(c,u[:15])for c in D]
        return p,[u[15+i]-val(p,c)for i,c in enumerate(raw)]
    bank=enum(9)
    counts=[0]*4
    rank=[]
    for k in range(1,10):
        for t in bank[k]:
            p,f=decode(t)
            for j in range(1,5):
                if k+j+1>11:continue
                v=mark((t,),j)-mark(t,j+1)/(j+1)
                zr(v)
                if j<4:
                    sh=13*G["e12"]*p[8]/36 if j==3 else Z
                    zr(v-dot(ds[j],f)+sh)
                counts[j-1]+=1
            if k<=9:
                zr(f[2])
            if k<=8:
                zr(dot(N[2][:2],f[:2]))
            if k==6:
                g=[dot(q,E(t)[:15]) for q in hook]
                for x in g[2:]:zr(x)
                rank.append(g[:2])
            if k==7 and 0 not in p[8]:
                for i in range(3):zr(f[i]+p[8]*G["v"][i])
                zr(p[7]-G["l7"]*p[8])
    assert counts==[486,200,85,37]
    assert any(0 not in a*d-b*c for (a,b),(c,d) in combinations(rank,2))
    s=((),)*7
    t=(s,);u=(t,)
    p,f=decode(t)
    f1=decode(u)[1]
    nu=nz(dot(N[2][:2],f[:2]))
    zr(f1[2]-nu)
    gate=nz(mark((u,),1)-mark(u,2)/2)
    zr(gate-ds[1][2]*nu)
    q4=[]
    for t in bank[7]:
        if all(size(u)<=5 for u in t):
            m=mark((t,),4)-mark(t,5)/5
            if 0 not in m:q4.append((key(t),m))
    assert q4
    k,v=min(q4,key=lambda t:t[0])
    print(label,"actual first through fourth covariance counts",*counts,"and true low rank two")
    print("size12 next safe paired / first covariance residual",nu.str(19),gate.str(19))
    print("literal safe size7 fourth-mark failure",k,v.str(19))

if __name__=="__main__":
    run("graft",graft,phi_stage)
    run("multisets",multi,phi_vec)
