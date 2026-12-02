#!/usr/bin/env python3
"""Independent fixed-slope first-two pole guard. Never uses the held second primitive."""
from hashlib import sha256
from itertools import permutations
from math import prod
from pathlib import Path
import runpy

OLD = Path(__file__).resolve().with_name("fixed_lobatto.py")
HASH = "3a2e9fec55d68f62859ea34fade849d0461c93f77de300aedd35b8eb6af3ec51"
assert sha256(OLD.read_bytes()).hexdigest() == HASH
P = runpy.run_path(str(OLD))
setup, ROOTS = P["setup"], P["ROOTS"]

def norm(B,g,h):
    assert g and g[-1]==1
    n=len(g)-1
    cols=[B.rem([0]*j+h,g) for j in range(n)]
    return B.det([[B.coeff(col,i) for col in cols] for i in range(n)])

def forward_contrast(B,R,Cs,gs,rho):
    return [B.powersum(B.sc(rho[r],B.coeff(Cs[r],i)*B.inv(gs[r])) for r in R)
            for i in range(6)]

def homogeneous_pole(B,Q,rho,r,s,g=None):
    ar=B.sc(rho[r],r**3*(r-2*s))
    bs=B.sc(rho[s],s**3*(2*r-s))
    d=B.add(ar,bs)
    n=B.add(B.sc(ar,s),B.sc(bs,r))
    dp,np=[[1]],[[1]]
    for _ in range(5):
        d1,n1=B.mul(dp[-1],d),B.mul(np[-1],n)
        if g is not None:
            d1,n1=B.rem(d1,g),B.rem(n1,g)
        dp.append(d1); np.append(n1)
    return B.powersum(B.product((Q[k],np[k],dp[5-k])) for k in range(6))

def run(p):
    B,R,gs=setup(p)
    Cs=B.cardinal(R)
    prods=[1]*4
    counts=[0,0,0]
    cofactor_indices=[]
    for z in R:
        X=[r for r in R if r!=z]
        C=B.cardinal(X)
        p5=[0]+B.hull(X)
        I=B.integral(p5)
        assert all(B.ev(I,r) for r in R)
        cards={r:B.sc([0]+c,B.inv(r)) for r,c in C.items()}
        B5=[[B.J(cards[t],r) for t in X] for r in X]
        def recover_sixth(rho):
            rho[z]=B.sc(B.powersum(B.sc(rho[r],B.ev(I,r)*Cs[r][5]) for r in X),
                        -B.inv(B.ev(I,z)*Cs[z][5]))
            return rho
        for d in range(7):
            slope=B.inv(d) if d else 0
            e=d-1 if d>=2 else 0
            def mat(A):
                return [[(v-(i==j)*(A+slope*r))%p for j,v in enumerate(row)]
                        for i,(r,row) in enumerate(zip(X,B5))]
            f=B.interp(list(range(6)),[B.det(mat(A)) for A in range(6)])
            assert len(f)==6 and f[-1]==p-1
            assert not any(f[:e]) and f[e]
            g=B.sc(f[e:],-1)
            assert len(g)==6-e and g[-1]==1
            if len(g)>1:
                def cofactor(j,i,A):
                    M=mat(A)
                    return (-1)**(i+j)*B.det([row[:j]+row[j+1:]
                                             for k,row in enumerate(M) if k!=i])%p
                row=[B.interp(list(range(5)),[cofactor(0,i,A) for A in range(5)])
                     for i in range(5)]
                guard=norm(B,g,row[0])
                assert guard, ("cofactor",p,z,d)
                cofactor_indices.append(0)
                prods[0]=prods[0]*guard%p
                counts[0]+=1
                rho=recover_sixth({r:B.sc(row[i],B.inv(C[r][4])) for i,r in enumerate(X)})
                Q=forward_contrast(B,R,Cs,gs,rho)
                for a,b in permutations(X,2):
                    h=B.rem(homogeneous_pole(B,Q,rho,a,b,g),g)
                    t=norm(B,g,h)
                    assert t,(p,z,d,a,b)
                    prods[1]=prods[1]*t%p
                    counts[1]+=1
            if d>=2:
                # A=0: only m_1,m_d may remain, and p5 vanishes on X.
                m=[0]*7
                m[1]=p5[d]
                m[d]=-p5[1]
                rho=recover_sixth({r:[sum(B.coeff(cards[r],k)*m[k]
                                         for k in range(1,6))*B.inv(C[r][4])%p]
                                    for r in X})
                assert all(v[0] for v in rho.values())
                prods[2]=prods[2]*prod(v[0] for v in rho.values())%p
                Q=forward_contrast(B,R,Cs,gs,rho)
                for a,b in permutations(X,2):
                    h=homogeneous_pole(B,Q,rho,a,b)
                    assert len(h)==1 and h[0], (p,z,d,a,b)
                    prods[3]=prods[3]*h[0]%p
                    counts[2]+=1
    assert counts==[36,720,600]
    assert prods == {202751:[89577,182851,49672,58482],
                     202987:[79647,191630,156620,112712]}[p]
    print(p,"cofactor and pole counts",counts,"products",prods,
          "selected cofactor rows",sorted(set(cofactor_indices)))

if __name__=="__main__":
    for prime in ROOTS:
        run(prime)
