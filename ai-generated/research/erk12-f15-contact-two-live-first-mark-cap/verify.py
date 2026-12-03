"""A literal two-live first read on the old-u contact, and original marking."""
from hashlib import sha256
from itertools import combinations
from math import comb
from os import environ
from pathlib import Path
import sys

R=Path(environ.get("RK_RESEARCH_DIR",Path(__file__).resolve().parent.parent))
P=R/"erk12-f15-rough-w-first-old-contact-nineteen-ten"
pin=(P/"MANIFEST.sha256").read_bytes()
assert sha256(pin).hexdigest()=="758eadd3b28388c356112a16c911a965d93a38ba227b54a63eb4d51b645ad017"
for line in pin.decode().splitlines():
    h,name=line.split()
    assert sha256((P/name).read_bytes()).hexdigest()==h
sys.path.insert(0,str(P))
from rooted import density,graft,multi,phi_stage,phi_vec,size,key
from tableau import ar,build,card,dot,mul,nodal,nz,O,val,Z,zr

def run(name,bank,calc):
    A,b,G=build()
    D,hook,old,_,_,_,raw,lam,_,_,_,_=G
    a,c,w,_=raw
    zr(a-old[2])
    move=ar("1/10")
    last=lam[1]*move/nz(lam[3])
    A[16][15]+=move
    A[16][8]-=move
    A[18][15]-=last
    A[18][8]+=last
    assert [len(r) for r in A]==list(range(19))
    clocks=[sum(row,Z) for row in A]
    for i in range(4):
        zr(clocks[15+i]-raw[i])
    T=[O-x for x in raw]
    N=[row[15:]+[Z]*(4-i) for i,row in enumerate(A[15:])]
    eta=[sum(lam[j]*T[j]*N[j][i] for j in range(4))-lam[i]*T[i]**2/2 for i in range(4)]
    zr(eta[0]-lam[1]*T[1]*move)
    nz(eta[0]);zr(eta[1]);nz(eta[2]);zr(eta[3])
    zr(N[2][1]-lam[1]*T[1]**2/(2*nz(lam[2]*T[2])))
    nz(N[2][1])
    K9=nodal(old)
    K=[val(K9,x) for x in raw]
    zr(K[0]);nz(K[1]);zr(K[2])
    f=calc(A)
    def old_data(v):return [dot(d,v[:15]) for d in D]
    def discrepancy(v,p):return [v[15+i]-val(p,x) for i,x in enumerate(raw)]
    def err(t):return dot(b,f(t))-O/density(t)
    def marks(t,j):return sum((-1)**k*comb(j,k)*err(t+((),)*k) for k in range(j+1))
    def rank2(M):return any(0 not in a*d-b*c for (a,b),(c,d) in combinations(M,2))
    lo=[]
    hi=[]
    failures=[]
    seen=0
    C=[card(old,i) for i in range(5,9)]
    K5=nodal(old[:5])
    for n,ts in enumerate(bank(9)):
        if n==0:continue
        for t in ts:
            v=f(t)
            p=old_data(v)
            u=f(t+((),))
            s=discrepancy(v,p)
            q=discrepancy(u,old_data(u))
            for i in range(4):zr(q[i]-raw[i]*s[i]-p[8]*K[i])
            zr(marks((t,),1)-marks(t,2)/2-dot(eta,s))
            seen+=1
            if n==6:
                g=[dot(d,v[:15]) for d in hook]
                for x in g[2:]:zr(x)
                lo.append(g[:2])
            elif n==7 and all(size(z)<=5 for z in t):
                f0=[dot(d,v[:15]) for d in hook[2:]]
                HH=[sum(f0[j]*C[j][i] for j in range(4)) for i in range(9)]
                for x in HH[7:]:zr(x)
                hi.append([HH[5]-K5[4]*HH[6],HH[6]])
            elif n==7 and 0 not in p[8] and 0 not in dot(eta,s):
                failures.append((key(t),dot(eta,s)))
    assert seen==486 and len(lo)==20 and len(hi)==28 and rank2(lo) and rank2(hi)
    assert failures
    failure=min(failures,key=lambda item:item[0])[1]
    t=((),)*9
    ff=discrepancy(f(t),old_data(f(t)))
    for a0,b0 in zip(ff,K,strict=True):zr(a0-b0)
    zr(marks((t,),1)-marks(t,2)/2)
    print(name,"486 true one-leaf and first-covariance identities; 20 low, 28 safe7; live two-site eta")
    print("original mixed size7 first read after contact modification",failure.str(19))

if __name__=="__main__":
    run("graft",graft,phi_stage)
    run("multisets",multi,phi_vec)
