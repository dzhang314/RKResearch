"""Exact padded fixed-clock determinants for the remaining early-shadow case."""

from itertools import permutations
from math import isqrt, prod


def d(x):
    return ((((132*x-330)*x+300)*x-120)*x+20)*x-1


def check(p, expected):
    assert 132 % p and all(p % k for k in range(2, isqrt(p)+1))
    roots=[x for x in range(p) if d(x) % p == 0]
    assert len(roots)==5 and not {0,1}.intersection(roots)
    assert all(d(1-x) % p == 0 for x in roots)

    def invdiv(x,y):
        assert y % p
        return x*pow(y%p,-1,p)%p

    def red(f):
        f=[x%p for x in f]
        while f and not f[-1]:
            f.pop()
        return f

    def add(*fs):
        return red([sum(f[k] if k<len(f) else 0 for f in fs)
                    for k in range(max(map(len,fs),default=0))])

    def mul(*fs):
        f=[1]
        for g in fs:
            if not f or not g:
                return []
            h=[0]*(len(f)+len(g)-1)
            for i,x in enumerate(f):
                for j,y in enumerate(g):
                    h[i+j]=(h[i+j]+x*y)%p
            f=red(h)
        return f

    def divide(f,g):
        assert g
        f=red(f)
        q=[0]*max(0,len(f)-len(g)+1)
        while len(f)>=len(g):
            k=len(f)-len(g)
            v=invdiv(f[-1],g[-1])
            q[k]=v
            for i,u in enumerate(g):
                f[k+i]=(f[k+i]-v*u)%p
            f=red(f)
        assert not f
        return red(q)

    def interp(f0,f1,f2):
        c=invdiv(f2-2*f1+f0,2)
        return red([f0,f1-f0-c,c])

    def res(f,g,n):
        # Padded degree n for both polynomials.
        assert len(f)<=n+1 and len(g)<=n+1
        f=[0]*(n+1-len(f))+f[::-1]
        g=[0]*(n+1-len(g))+g[::-1]
        mat=[[0]*i+f+[0]*(n-i-1) for i in range(n)]
        mat += [[0]*i+g+[0]*(n-i-1) for i in range(n)]
        value=1
        for k in range(2*n):
            j=next((j for j in range(k,2*n) if mat[j][k]%p),None)
            if j is None:
                return 0
            if j!=k:
                mat[k],mat[j]=mat[j],mat[k]
                value=-value
            value=value*mat[k][k]%p
            inv=pow(mat[k][k]%p,-1,p)
            for i in range(k+1,2*n):
                a=mat[i][k]*inv%p
                for j in range(k+1,2*n):
                    mat[i][j]=(mat[i][j]-a*mat[k][j])%p
                mat[i][k]=0
        return value%p

    raw=[];fixed=[];guards=[]
    for U,W,Z0 in permutations(roots,3):
        w,z=invdiv(W,U),invdiv(Z0,U)

        def Q(x):
            return x*(x-1)%p

        def B(x):
            return x*(x-1)*(x-w)%p

        def JX(x):
            return invdiv(x*x,2)

        def JQ(x):
            return invdiv(x*x*(2*x-3),6)

        def JB(x):
            return invdiv(x*x*(3*x*x-4*(w+1)*x+6*w),12)

        def JF(x):
            return invdiv(x*x*(12*x**3-15*(1+w+z)*x*x
                              +20*(w+z+w*z)*x-30*w*z),60)

        gs=JQ(w)*JF(1)*JF(w)*JF(z)%p
        assert gs
        guards.append(gs)
        R=invdiv(-1,6*JQ(w))

        def K(x):
            return (x-1)*(x-w)%p

        def lin(x,A,B0):
            return invdiv(A*(w-x)+B0*(x-1),w-1)

        def quad(x,A,B0,C):
            return (lin(x,A,B0)+invdiv(K(x)*(C-lin(z,A,B0)),K(z)))%p

        k=invdiv(1,6)
        n21=(R*JX(w)-JX(1))%p

        def base(Z,x,rho):
            # Affine in Z, and for rho=0 degree <=2 in x.
            LB=lambda t:quad(t,-JB(1),-R*JB(w),-Z*JB(z))
            LF=lambda t:quad(t,-JF(1),-R*JF(w),-Z*JF(z))
            n32=invdiv(Z*JQ(z)+k,R*Q(w))
            n31=(Z*JX(z)-JX(1)-R*w*n32)%p
            G=lambda t:quad(t,0,n21,(n31+n32)%p)
            tau=invdiv((w-1)*n32,K(z))
            if rho is None:
                rho=invdiv(-LF(x),JF(x))
            H3=invdiv(rho*JB(x)+LB(x),B(z))
            m2=invdiv(rho*JQ(x)+k-Q(z)*H3,R*Q(w))
            m1=(rho*JX(x)-JX(1)-R*w*m2-z*H3)%p
            return ((m1+m2-G(x))%p,H3,
                    ((w-1)*m2-tau*K(x))%p,((z-1)*H3)%p)

        for Y0 in roots:
            if Y0 in (U,W,Z0):
                continue
            y=invdiv(Y0,U)
            assert JF(y)
            E=[]; M=[]
            for Z in (0,1,2):
                f,h,g,h2=base(Z,y,None)
                E.append((Z*f+h)%p)
                M.append((Z*g+h2)%p)
            value=res(interp(*E),interp(*M),2)
            assert value
            fixed.append(value)

        F0=interp(*(lin(x,-JF(1),-R*JF(w)) for x in (0,1,2)))
        Kp=mul([-1,1],[-w,1])
        Dp=mul([JF(z)],Kp)
        Np=add(mul([K(z)],F0),mul([-lin(z,-JF(1),-R*JF(w))],Kp))
        a0=list(zip(*(base(0,x,0) for x in (0,1,2))))
        a1=list(zip(*(base(1,x,0) for x in (0,1,2))))
        r1,h3,r2,h3m=[add(mul(Dp,interp(*v0)),
                         mul(Np,add(interp(*v1),mul([-1],interp(*v0)))))
                       for v0,v1 in zip(a0,a1)]
        E=add(mul(Np,r1),mul(Dp,h3))
        M=add(mul(Np,r2),mul(Dp,h3m))
        factor=mul(Kp,[-z,1])
        val=res(divide(E,factor),divide(M,factor),3)
        assert val
        raw.append(val)

    assert len(guards)==len(raw)==60 and len(fixed)==120
    result=tuple(prod(f)%p for f in (guards,fixed,raw))
    if expected is not None:
        assert result==expected
    print(f"EXACT: {p}, 120 fixed and 60 free-head padded determinants, products {result}")


check(479,(467,28,467))
check(491,(432,353,206))
