#!/usr/bin/env python3
"""Fixed-grid head substitutions in the middle and later escaping placements."""
from itertools import permutations
from math import isqrt, prod

D=[1,-27,225,-825,1485,-1287,429]
G=[0]+D
ROOTS={202751:[8122,39185,86172,116580,163567,194630],
       202987:[9318,19286,22445,180543,183702,193670]}
EXPECTED={202751:([148621,150068],[81182,149353,93025]),
          202987:([147173,165612],[18404,80744,93160])}

class Fp:
    def __init__(self,p):
        assert p>8 and all(p%i for i in range(2,isqrt(p)+1))
        self.p=p

    def inv(self,x): return pow(x%self.p,-1,self.p)

    def ev(self,f,x):
        a=0
        for c in reversed(f): a=(a*x+c)%self.p
        return a

    def mul(self,f,g):
        h=[0]*(len(f)+len(g)-1)
        for i,a in enumerate(f):
            for j,b in enumerate(g): h[i+j]=(h[i+j]+a*b)%self.p
        return h

    def hull(self,R):
        out=[1]
        for r in R: out=self.mul(out,[-r,1])
        return out

    def J(self,f,t):
        return sum(a*pow(t,j+1,self.p)*self.inv(j+1)
                   for j,a in enumerate(f))%self.p

    def card(self,R):
        out={}
        for r in R:
            a=self.hull(t for t in R if t!=r)
            out[r]=[u*self.inv(self.ev(a,r))%self.p for u in a]
        return out

    def det(self,mat):
        p=self.p
        mat=[list(r) for r in mat]
        n=len(mat)
        d=1
        for i in range(n):
            k=next((k for k in range(i,n) if mat[k][i]%p),None)
            if k is None:return 0
            if k!=i: mat[i],mat[k]=mat[k],mat[i];d=-d
            v=mat[i][i]%p
            d=d*v%p
            for j in range(i+1,n):
                h=mat[j][i]*self.inv(v)%p
                for m in range(i+1,n):
                    mat[j][m]=(mat[j][m]-h*mat[i][m])%p
        return d%p


def check(p,R):
    B=Fp(p)
    assert len(R)==len(set(R))==6 and all(r not in (0,1) for r in R)
    assert [c%p for c in D]==[D[-1]*a%p for a in B.hull(R)] and D[-1]%p
    assert set(R)=={(1-r)%p for r in R}
    gp=[i*v for i,v in enumerate(G)][1:]
    beta={r:B.J(f,1) for r,f in B.card(R+[0,1]).items()}
    g={r:beta[(1-r)%p]*B.ev(gp,1-r)%p for r in R}
    assert all(g.values())
    assert all((a-2*b)%p for a,b in permutations(R,2))
    V={r:[pow(1-r,j,p)*g[r]%p for j in range(5)] for r in R}
    dot=lambda f,h:sum(a*b for a,b in zip(f,h))%p
    mid=[1,1]; later=[1,1,1]; total=0

    for A in permutations(R,5):
        a,b=A[:2]
        z=next(r for r in R if r not in A)
        first=[(a**3*(a-2*b)*u+b**3*(2*a-b)*v)%p for u,v in zip(V[a],V[b])]
        F={}
        cards={}
        data={}
        top={}
        for m in (4,5):
            X=A[:m]
            F[m]=B.hull([0]+list(X))
            cards[m]=B.card(X)
            data[m]={r:[B.J(F[m],r)*u%p for u in V[r]] for r in R}
            top[m]=[sum(cards[m][r][-1]*data[m][r][i] for r in X)%p for i in range(5)]
        def row(m,x):
            return [sum(B.ev(cards[m][r],x)*data[m][r][i] for r in A[:m])%p
                    for i in range(5)]
        assert all(B.J(F[5],r) for r in R)
        for j,xi in enumerate((z,1)):
            det=B.det([first,top[4],top[5],row(4,xi),row(5,xi)])
            assert det
            mid[j]=mid[j]*det%p

        # Four genuinely linear rows on the forward P coefficients:
        # first two, j=5 top cancellation, the paid square at z, and
        # T3(1)=0 at the only remaining possible early head.
        c4=cards[4]
        delta=[(data[5][z][i] -
                sum(B.ev(c4[r],z)*data[5][r][i] for r in A[:4]))%p for i in range(5)]
        rows=[first,top[5],delta,row(5,1)]
        P=[(-1)**i*B.det([r[:i]+r[i+1:] for r in rows])%p for i in range(5)]
        assert P[-1] and all(dot(P,r)==0 for r in rows)
        val={r:dot(P,V[r]) for r in R}
        assert all(val.values())
        # Cardinal basis p in degree <=5 anchored at 0, at the
        # actual five weighted slots values (r-1)/V_r.
        q=B.card([0]+list(A))
        t={r:sum(B.J(q[s],r)*(s-1)*B.inv(val[s]) for s in A)%p for r in A}
        dm=[sum(pow(r,j,p)*cards[5][r][-1]*val[r]*t[r]*B.inv(r-1)
                for r in A)%p for j in range(3)]
        d=(dm[0]*dm[2]-dm[1]*dm[1])%p
        assert d
        for i,x in enumerate((P[-1],prod(val.values())%p,d)): later[i]=later[i]*x%p
        total+=1
    assert total==720 and (mid,later)==EXPECTED[p]
    print(f"{p}: {total} orders; middle matrices at z and 1 {mid}; later rank/residue/Hankel {later}")


if __name__=="__main__":
    for p,R in ROOTS.items():check(p,R)
