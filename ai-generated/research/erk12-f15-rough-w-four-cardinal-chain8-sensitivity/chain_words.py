"""Exact earlier receipts and genuinely unpaid original d1 tests."""
from sensitive import G
from chain_bound import read
import sys
sys.path.insert(0,str(G))
import original
sys.path.pop(0)
from quad import tableau,ar,Z,O,I,mul,val,card,graft,multi,phi_stage,phi_vec,density,key
from math import comb

def verify(name,make,calc,A,b,D,q,N,U,V):
    phi=calc(A);T=make(8)
    dot=tableau.dot;zr=tableau.zr
    wsum=[]
    n0=0
    def E(t):return dot(b,phi(t))-O/density(t)
    def mark(t,m,p=False):
        return sum((-1)**j*comb(m,j)*E(tuple(sorted(((t,)if p else t)+((),)*j)))for j in range(m+1))
    for n in range(1,9):
        for t in T[n]:
            p=phi(t);z=[dot(r,p[:15])for r in D]
            f=[p[15+i]-val(z,x)for i,x in enumerate(U["raw"])]
            zr(f[2]);zr(dot(U["d2"],f[:2]))
            # Original paired adjoint: independent size 11 marked comparison.
            zr(mark(t,2,True)-mark(t,3)/3)
            if n==8:
                un=(t,);p=phi(un);diff=p[17]-p[14]
                r=mark(un,1,True)-mark(un,2)/2
                zr(r+U["lam"][2]*(O-U["raw"][2])**2*diff/2)
                if 0 not in r:wsum.append((key(t),r))
                if t==((),)*7:zr(r)
            n0+=1
    assert n0==200
    assert wsum
    first=min(wsum,key=lambda x:x[0])
    print(name,"all 200 original paired d2 comparisons vanish; safe bush8 still paid")
    print(name,"next raw-w d1 obstructions",len(wsum),"first underlying tree",first[0],first[1].str(22))

if __name__=="__main__":
    original.read=read
    data=original.build()
    verify("graft + scalar",graft,phi_stage,*data)
    verify("multisets + vectors",multi,phi_vec,*data)
