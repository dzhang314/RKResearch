"""Exact real no-pole branch scalar obstruction, standard library only."""
from math import comb,isqrt,prod
D=(1,-27,225,-825,1485,-1287,429)

def Leg(n):return tuple((-1)**(n-i)*comb(n,i)*comb(n+i,i) for i in range(n+1))

def run(p):
    def tr(f):
        z=[c%p for c in f]
        while z and z[-1]==0:z.pop()
        return z
    def sc(f,t):return tr([c*t for c in f])
    def add(f,g):
        return tr([(f[i] if i<len(f) else 0)+(g[i] if i<len(g) else 0)
                   for i in range(max(len(f),len(g)))])
    def sub(f,g):return add(f,sc(g,-1))
    def mul(f,g):
        if not f or not g:return []
        z=[0]*(len(f)+len(g)-1)
        for i,a in enumerate(f):
            for j,b in enumerate(g):z[i+j]+=a*b
        return tr(z)
    def div(f,g):
        z=[0]*max(0,len(f)-len(g)+1)
        i0=pow(g[-1],-1,p)
        while len(f)>=len(g):
            j=len(f)-len(g);z[j]=f[-1]*i0%p
            f=sub(f,[0]*j+sc(g,z[j]))
        return tr(z),f
    def product(ff):
        cur=[1]
        for f in ff:cur=mul(cur,f)
        return cur
    def rp(xs):return product(tr([-x,1]) for x in xs)
    def ev(f,x):
        w=0
        for c in reversed(f):w=(w*x+c)%p
        return w
    def J(f,x,k):return sum(c*pow(x,j+k+1,p)*pow(j+k+1,-1,p)
                            for j,c in enumerate(f))%p
    def deriv(f):return tr(j*f[j] for j in range(1,len(f)))
    def det(rows):
        d=1
        for i in range(len(rows)):
            k=next((j for j in range(i,len(rows)) if rows[j][i]),None)
            if k is None:return 0
            if i!=k:rows[i],rows[k]=rows[k],rows[i];d=-d
            v=rows[i][i];d=d*v%p
            for j in range(i+1,len(rows)):
                c=rows[j][i]*pow(v,-1,p)%p
                rows[j]=[(x-c*y)%p for x,y in zip(rows[j],rows[i])]
        return d%p
    def res(f,g,n,m):
        assert len(f)==n+1 and len(g)==m+1
        return det([[0]*j+h[::-1]+[0]*(count-1-j)
                    for h,count in ((f,m),(g,n)) for j in range(count)])
    roots=[x for x in range(p) if not ev(D,x)]
    assert len(roots)==6 and D[-1]%p and 0 not in roots and 1 not in roots
    assert tr(D)==sc(rp(roots),429)
    L7=Leg(7);assert deriv(L7)==sc(D,56)
    lob=[0,1]+roots
    B=rp(lob); Bd=deriv(B)
    zres=[];eres=[]
    for a in roots:
        rs=[r for r in roots if r!=a]
        P=rp(rs);dp=deriv(P)
        F=[];K0=[];K1=[];data=[]
        for r in rs:
            pr=ev(dp,r);T=J(P,r,1)
            S=(J(P,1,0)-J(P,r,0)-J(P,1,1)+J(P,r,1))%p
            beta=J(rp(x for x in lob if x!=r),1,0)*pow(ev(Bd,r),-1,p)%p
            assert beta==pow(56*ev(L7,r)**2,-1,p)
            v=(-beta*pr*T*S)%p
            assert pr and T and S and v
            c=sc(rp(x for x in rs if x!=r),pow(pr,-1,p))
            F=add(F,sc(c,v))
            K0=add(K0,sc(c,T*pow(v,-1,p)))
            K1=add(K1,sc(c,r*T*pow(v,-1,p)))
            data.append((r,pr,T,v))
        assert len(F)==5 and P[0] and ev(P,a)
        assert all(ev(F,r)==v for r,pr,T,v in data)
        Z0=sub(K0,sc(P,ev(K0,0)*pow(P[0],-1,p)))
        Z1=sub(K1,sc(P,ev(K1,0)*pow(P[0],-1,p)))
        z=tr([ev(Z1,a),-ev(Z0,a)])
        n=tr([a*ev(K1,a),-a*ev(K0,a)])
        d=res(F,z,4,1);assert d;zres.append(d)
        E=[]
        for r,pr,T,v in data:
            G,m=div(sub(F,[v]),tr([-r,1]));assert not m
            read=sub(mul(z,tr([J(K1,r,1),-J(K0,r,1)])),
                     mul(n,tr([J(Z1,r,0),-J(Z0,r,0)])))
            E=add(E,sc(mul(G,read),pow(T*pr,-1,p)))
        E=div(E,F)[1]
        d=res(F,E,4,3);assert d;eres.append(d)
    assert len(zres)==len(eres)==6
    return prod(zres)%p,prod(eres)%p

if __name__=="__main__":
    for p in (1237,1361):
        assert all(p%i for i in range(2,isqrt(p)+1))
        out=run(p)
        assert out=={1237:(5,1137),1361:(283,1126)}[p]
        print(p,out)
