"""Exact three-orientation pencil certificate, standard library only."""
from itertools import permutations
from math import isqrt, prod

D0=(1,-27,225,-825,1485,-1287,429)

def runner(p):
    def a(f):
        z=[c%p for c in f]
        while z and z[-1]==0:z.pop()
        return z
    def sc(f,c):return a([c*d for d in f])
    def add(f,g):
        return a([(f[i] if i<len(f) else 0)+(g[i] if i<len(g) else 0)
                  for i in range(max(len(f),len(g)))])
    def sub(f,g):return add(f,sc(g,-1))
    def mul(f,g):
        if not f or not g:return []
        z=[0]*(len(f)+len(g)-1)
        for i,u in enumerate(f):
            for j,v in enumerate(g):z[i+j]+=u*v
        return a(z)
    def M(*ff):
        z=[1]
        for f in ff:z=mul(z,f)
        return z
    def A(*ff):
        z=[]
        for f in ff:z=add(z,f)
        return z
    def powr(f,k):return M(*([f]*k))
    def exactdiv(f,g):
        z=[0]*max(0,(len(f)-len(g)+1))
        iv=pow(g[-1],-1,p)
        while len(f)>=len(g):
            k=len(f)-len(g)
            z[k]=f[-1]*iv%p
            f=sub(f,[0]*k+sc(g,z[k]))
        assert not f
        return a(z)
    def homog(f,n,d):
        return A(*(sc(M(powr(n,i),powr(d,len(f)-1-i)),c)
                   for i,c in enumerate(f)))
    def res(f,g,n,m):
        assert len(f)==n+1 and len(g)==m+1
        rows=[]
        for q,count in ((f,m),(g,n)):
            for j in range(count):rows.append([0]*j+q[::-1]+[0]*(count-1-j))
        val=1
        for col in range(n+m):
            row=next((r for r in range(col,n+m) if rows[r][col]),None)
            if row is None:return 0
            if row!=col:rows[row],rows[col]=rows[col],rows[row];val=-val
            v=rows[col][col]%p
            val=val*v%p
            vi=pow(v,-1,p)
            for r in range(col+1,n+m):
                e=rows[r][col]*vi%p
                for j in range(col,n+m):
                    rows[r][j]=(rows[r][j]-e*rows[col][j])%p
        return val%p
    X=[0,1]
    roots=[x for x in range(p) if not sum(z*pow(x,i,p) for i,z in enumerate(D0))%p]
    assert len(roots)==6 and D0[-1]%p and 0 not in roots and 1 not in roots
    assert a(D0)==sc(M(*(a([-x,1]) for x in roots)),D0[-1])
    out=([],[],[])
    for b,t in permutations(roots,2):
        def W(j):
            return (pow(b,j+4,p)*pow(j+4,-1,p)
                    -(b+t)*pow(b,j+3,p)*pow(j+3,-1,p)
                    +b*t*pow(b,j+2,p)*pow(j+2,-1,p))%p
        w0,w1,w2,w3=map(W,range(4))
        dx=(w0*w2-w1*w1)%p
        assert dx
        u=(w1*w2-w0*w3)*pow(dx,-1,p)%p
        v=(w1*w3-w2*w2)*pow(dx,-1,p)%p
        V=[v,u,1]
        P=M(*(a([-y,1]) for y in roots if y not in (b,t)))
        Q=M(X,a([-b,1]),V)
        q1,q2,q3=Q[1:4]
        assert q1 and q2
        # tau is one of the first two labels. The third is n/d.
        d=a([t*t,-4*t,1]);n=a([0,-t*t,-t])
        vz=homog(V,n,d);tz=M(n,sub(n,sc(d,b)),vz)
        f=sub(M(P,tz),M(Q,homog(P,n,d)))
        g=sub(M(a([-b,1]),V,n,
                A(sc(M(n,n),3),sc(M(a([t,1]),n,d),-4),sc(M(X,d,d),6*t))),
              M(sub(n,sc(d,b)),vz,X,X,a([2*t,-1])))
        pivot=M(X,a([-t,1]),a([-2*t,1]))
        f=exactdiv(f,pivot);g=exactdiv(g,M(X,pivot))
        out[0].append(res(f,g,9,6))
        # Reduce quartics by X^2-s X+n/d, then clear each coefficient.
        def red(f,n,d):
            f0,f1,f2,f3,f4=f
            r0=A(sc(M(d,d),f0),sc(M(n,d),-f2),sc(M(X,n,d),-f3),
                 sc(sub(M(n,n),M(X,X,n,d)),f4))
            r1=A(sc(d,f1),sc(M(X,d),f2),sc(sub(M(X,X,d),n),f3),
                 sc(sub(M(X,X,X,d),sc(M(X,n),2)),f4))
            return r0,r1
        def common_ratio(n,d):
            p0,p1=red(P,n,d); t0,t1=red(Q,n,d)
            return sub(M(p0,t1),M(p1,t0)),t0,t1
        # tau is the third label.
        d=a([6*t,-1]);n=a([0,0,t])
        f,t0,t1=common_ratio(n,d)
        u0=M(n,sub(M(X,X,d),sc(n,3)))
        u1=M(X,sub(sc(n,4),M(X,X,d)))
        g=exactdiv(sub(M(t0,u1),M(t1,u0)),powr(X,4))
        expanded=sc(A(sc(M(a([3*q3,2]),X,X),t*t),
                      sc(M(a([-3*q1,q2]),d),t),sc(M(d,d),q1)),-t)
        assert g==expanded
        out[1].append(res(f,g,6,3))
        # All three labels are outside tau.
        d=a([6*q3,6]);n=a([0,-q2])
        f=sub(sc(M(X,a([3*q3,4])),q2*q2),
              sc(A(M(X,d,d),sc(d,3*q2)),q1))
        g,_,_=common_ratio(n,d)
        out[2].append(res(f,g,3,6))
    assert all(len(z)==30 and all(z) for z in out)
    return tuple(prod(z)%p for z in out)

if __name__=="__main__":
    for p in (1237,1361):
        assert all(p%k for k in range(2,isqrt(p)+1))
        r=runner(p)
        assert r=={1237:(1087,299,336),1361:(374,1155,445)}[p]
        print(p, r)
