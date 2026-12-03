"""Original raw word receipts and two visibly separate order-twelve failures."""
from math import comb
from itertools import combinations
from sys import path
from second import P,dot,val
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
    mixed=[]
    for k in range(1,10):
        for t in bank[k]:
            p,f=decode(t)
            for j in range(1,5):
                if k+j+1>11:continue
                v=mark((t,),j)-mark(t,j+1)/(j+1)
                zr(v)
                if j<4:
                    shift=13*G["eps"][0]*p[8]/36 if j==3 else Z
                    zr(v-dot(ds[j],f)+shift)
                counts[j-1]+=1
            if k<=8:
                zr(f[1]);zr(f[2])
            if k==6:
                u=[dot(q,E(t)[:15])for q in hook]
                for x in u[2:]:zr(x)
                rank.append(u[:2])
            if k==7 and 0 not in p[8]:
                for i in range(3):zr(f[i]+p[8]*G["v"][i])
                zr(p[7]-G["l7"]*p[8])
                mark0=t+((),)
                e0=mark((mark0,),3)-mark(mark0,4)/4
                zr(e0-p[8]*ds[3][0]*G["v"][0]*(G["mark"]-G["eff"]))
                mixed.append((key(t),nz(e0)))
    assert counts==[486,200,85,37]
    assert any(0 not in a*d-b*c for (a,b),(c,d) in combinations(rank,2))
    s=((),)*7
    t=(s,);u=t+((),)
    p,f=decode(t)
    br=nz(f[1])
    gate=nz(mark((u,),1)-mark(u,2)/2)
    zr(gate-ds[1][1]*(raw[1]-raw[2])*br)
    print(label,"first through fourth original counts",*counts,"true low rank 2 and",len(mixed),"failed mixed next d3 marks")
    print("literal next b value and first-mark failure",br.str(19),gate.str(19))
    print("original third mark on one-leaf mixed input",min(mixed,key=lambda q:q[0])[1].str(19))

if __name__=="__main__":
    run("graft",graft,phi_stage)
    run("multisets",multi,phi_vec)
