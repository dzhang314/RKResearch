"""Exact six-root quartic factor obstruction. Standard library only."""
from math import comb, isqrt, prod

D=(1,-27,225,-825,1485,-1287,429)
def Leg(n):return tuple((-1)**(n-j)*comb(n,j)*comb(n+j,j) for j in range(n+1))

def replay(p):
    def trim(f):
        z=[c%p for c in f]
        while z and not z[-1]:z.pop()
        return z
    def sc(f,c):return trim([c*d for d in f])
    def add(f,g):
        return trim([(f[i] if i<len(f) else 0)+(g[i] if i<len(g) else 0)
                     for i in range(max(len(f),len(g)))])
    def sub(f,g):return add(f,sc(g,-1))
    def mul(f,g):
        if not f or not g:return []
        z=[0]*(len(f)+len(g)-1)
        for i,a in enumerate(f):
            for j,b in enumerate(g):z[i+j]+=a*b
        return trim(z)
    def A(*ff):
        z=[]
        for f in ff:z=add(z,f)
        return z
    def M(*ff):
        z=[1]
        for f in ff:z=mul(z,f)
        return z
    def ev(f,x):
        y=0
        for c in reversed(f):y=(y*x+c)%p
        return y
    def rp(xs):return M(*(trim([-x,1]) for x in xs))
    def dn(f):return trim([j*f[j] for j in range(1,len(f))])
    def J(f,x,offset):
        return sum(c*pow(x,j+offset+1,p)*pow(j+offset+1,-1,p)
                   for j,c in enumerate(f))%p
    def determinant(rows):
        d=1
        for i in range(len(rows)):
            k=next((j for j in range(i,len(rows)) if rows[j][i]),None)
            if k is None:return 0
            if k!=i:rows[k],rows[i]=rows[i],rows[k];d=-d
            v=rows[i][i]
            d=d*v%p
            for j in range(i+1,len(rows)):
                q=rows[j][i]*pow(v,-1,p)%p
                rows[j]=[(x-q*y)%p for x,y in zip(rows[j],rows[i])]
        return d%p
    def resultant33(f,g):
        assert len(f)==len(g)==4
        rows=[[0]*j+h[::-1]+[0]*(2-j) for h in (f,g) for j in range(3)]
        return determinant(rows)
    roots=[x for x in range(p) if not ev(D,x)]
    assert len(roots)==6 and D[-1]%p and 0 not in roots and 1 not in roots
    assert trim(D)==sc(rp(roots),429)
    allroots=[0,1]+roots
    hull=rp(allroots)
    L6,L7=Leg(6),Leg(7)
    assert dn(L7)==sc(D,56)
    lcs,pivots,resultants=[],[],[]
    for a in roots:
        nodes=[x for x in roots if x!=a]
        Q=rp(nodes); qd=dn(Q)
        F=[]; sigma=[0,0,0]; data=[]
        for r in nodes:
            beta=J(rp(x for x in allroots if x!=r),1,0)*pow(ev(dn(hull),r),-1,p)%p
            # Separate consistency check with the standard shifted Lobatto mass.
            assert beta==pow(56*ev(L7,r)**2,-1,p)
            T=J(Q,r,1)
            S=(J(Q,1,0)-J(Q,r,0)-J(Q,1,1)+J(Q,r,1))%p
            H=(ev(L6,r)+ev(L7,r))%p
            qv=ev(qd,r)
            datum=-beta*qv*T*S%p
            assert T and S and H and qv and beta
            data.append((r,datum))
            F=add(F,sc(rp(x for x in nodes if x!=r),datum*pow(qv,-1,p)))
            for j in range(3):sigma[j]=(sigma[j]+pow(r,j,p)*H*pow(T*qv,-1,p))%p
        assert all(ev(F,r)==datum for r,datum in data)
        assert len(F)==5 and sigma[0]
        lcs.append(F[-1]);pivots.append(sigma[0])
        f0,f1,f2,f3,f4=F
        X=[0,1]
        v=sc([-sigma[2],-sigma[1]],pow(sigma[0],-1,p))
        A0=A([f0],sc(v,-f2),sc(M(X,v),f3),sc(sub(M(v,v),M(X,X,v)),f4))
        A1=A([f1],sc(X,-f2),sc(sub(M(X,X),v),f3),
             sc(add(sc(M(X,X,X),-1),sc(M(X,v),2)),f4))
        d=resultant33(A0,A1)
        assert d
        resultants.append(d)
    return prod(lcs)%p,prod(pivots)%p,prod(resultants)%p

if __name__=="__main__":
    for p in (1237,1361):
        assert all(p%j for j in range(2,isqrt(p)+1))
        r=replay(p)
        assert r=={1237:(748,43,1087),1361:(954,661,1335)}[p]
        print(p,r)
