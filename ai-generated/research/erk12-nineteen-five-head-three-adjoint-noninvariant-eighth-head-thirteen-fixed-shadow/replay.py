"""Fixed-shadow genuine head at 13: exact saturated and padded resultants."""

from itertools import permutations
from math import isqrt, prod


def d(x):
    return ((((132*x-330)*x+300)*x-120)*x+20)*x-1


def run(p, expected):
    assert 132 % p and all(p % k for k in range(2, isqrt(p)+1))
    roots = [x for x in range(p) if d(x) % p == 0]
    assert len(roots) == 5 and not {0, 1}.intersection(roots)
    assert all(d(1-x) % p == 0 for x in roots)

    def div(x, y):
        assert y % p
        return x*pow(y % p, -1, p) % p

    def red(f):
        f = [x % p for x in f]
        while f and not f[-1]:
            f.pop()
        return f

    def add(*fs):
        return red([sum(f[k] if k < len(f) else 0 for f in fs)
                    for k in range(max(map(len, fs), default=0))])

    def mul(*fs):
        f = [1]
        for g in fs:
            if not f or not g:
                return []
            h = [0]*(len(f)+len(g)-1)
            for i,x in enumerate(f):
                for j,y in enumerate(g):
                    h[i+j]=(h[i+j]+x*y) % p
            f = red(h)
        return f

    def sub(f,g):
        return add(f,mul([-1],g))

    def exactdiv(f,g):
        assert g
        f = f[:]
        q = [0]*max(0,len(f)-len(g)+1)
        while len(f)>=len(g):
            k = len(f)-len(g)
            u = div(f[-1],g[-1])
            q[k] = u
            for i,v in enumerate(g):
                f[k+i]=(f[k+i]-u*v) % p
            f=red(f)
        assert not f
        return red(q)

    def sylvester(f,n,g,m):
        assert len(f)<=n+1 and len(g)<=m+1
        f = [0]*(n+1-len(f))+f[::-1]
        g = [0]*(m+1-len(g))+g[::-1]
        mat = [[0]*i+f+[0]*(m-i-1) for i in range(m)]
        mat += [[0]*i+g+[0]*(n-i-1) for i in range(n)]
        det = 1
        for k in range(m+n):
            pivot=next((i for i in range(k,m+n) if mat[i][k] % p), None)
            if pivot is None:
                return 0
            if pivot!=k:
                mat[pivot],mat[k]=mat[k],mat[pivot]
                det=-det
            det=det*mat[k][k] % p
            inverse=pow(mat[k][k] % p,-1,p)
            for i in range(k+1,m+n):
                coef=mat[i][k]*inverse % p
                for j in range(k+1,m+n):
                    mat[i][j]=(mat[i][j]-coef*mat[k][j]) % p
                mat[i][k]=0
        return det % p

    def res2(f,g):
        # For polynomials in x with coefficients in F_p[R].
        c,b,a=f
        h,e,d=g
        v=sub(mul(a,h),mul(c,d))
        w=sub(mul(a,e),mul(b,d))
        q=sub(mul(b,h),mul(c,e))
        return sub(mul(v,v),mul(w,q))

    def interp(f0,f1,f2):
        f2=mul(add(f2,mul([-2],f1),f0),[div(1,2)])
        return f0,sub(sub(f1,f0),f2),f2

    sums = {(same,j):[] for same in (False,True) for j in (16,17)}
    onsets = {j:[] for j in (16,17)}
    modes = {(same,j):[0,0,0] for same in (False,True) for j in (16,17)}
    for U,W,Z0 in permutations(roots,3):
        w,z = div(W,U),div(Z0,U)
        for A0 in [1,*roots]:
            if A0==U:
                continue
            a,same=div(A0,U), A0==W

            def S(x):
                return x*(x-a) % p

            def Q(x):
                return x*(x-1) % p

            def B(x):
                return x*(x-1)*(x-w) % p

            def js(x,c):
                return div(x*x*(2*x-3*c),6)

            def jb(x):
                return div(x*x*(3*x*x-4*(w+1)*x+6*w),12)

            def jf(x):
                return div(x*x*(12*x**3-15*(w+z+1)*x*x
                                +20*(w*z+w+z)*x-30*w*z),60)

            assert jb(z) and all(jf(x) for x in (1,w,z))
            for j in (16,17):
                def data(R,T,x):
                    def lin(t,V,W0):
                        return div(V*(w-t)+W0*(t-1),w-1)

                    def lead(V,W0,Z1):
                        return div(Z1-lin(z,V,W0),(z-1)*(z-w))

                    def quad(t,V,W0,Z1):
                        return (lin(t,V,W0)+(t-1)*(t-w)*lead(V,W0,Z1)) % p

                    if same:
                        LB=lambda t:lin(t,-jb(1),-R*jb(w))
                        Z=div(-LB(z),jb(z))
                        L=T
                    else:
                        Z=T
                        LB=lambda t:quad(t,-jb(1),-R*jb(w),-Z*jb(z))
                        L=div(lead(-jb(1),-R*jb(w),-Z*jb(z)),a-w)
                    LQ=lambda t:(lin(t,-js(1,1),-R*js(w,1))+L*(t-1)*(t-w)) % p
                    G2=(div(-a*a*L,(a-1)*(2-3*a)) if j==17
                        else div(-a*(2*a-3)*L,a-1))
                    sig=div(-js(1,a)+R*js(w,a),S(1)*(w-1))
                    G=lambda t:((t-1)*(sig+G2*(t-w))) % p
                    U3=div(Z*js(z,1)+LQ(z),Q(w))
                    n31=div(Z*js(z,a)-js(1,a)-S(w)*U3,S(1))
                    rtau=div((w-1)*U3,(z-1)*(z-w))
                    F=quad(x,-jf(1),-R*jf(w),-Z*jf(z))
                    H3=div(LB(x),B(z))
                    H2=div(LQ(x)-Q(z)*H3,Q(w))
                    n41=div(-js(1,a)-S(w)*H2-S(z)*H3,S(1))
                    V=((w-1)*H2-rtau*(x-1)*(x-w)) % p
                    return U3,(n31-G(z)) % p,F,H3,H2,(n41-G(x)) % p,V

                def affine(x):
                    v0,v1,v2=data(0,0,x),data(1,0,x),data(0,1,x)
                    return [(a,(b-a)%p,(c-a)%p) for a,b,c in zip(v0,v1,v2)]

                aff=affine(0)
                u0,u1,u2=aff[0]
                l0,l1,l2=aff[1]
                A=red([u2,l2])
                BB=red([u0,u1+l0,l1])
                N=mul(BB,[-1])
                if not same:
                    assert len(A)==2 and len(N)==3 and A[0] and N[0]
                    on=sylvester(A,1,BB,2)
                    assert on
                    onsets[j].append(on)
                    factor=mul([0,1],A,A,N)
                    bounds=(8,6,12)
                else:
                    Z=red([div(jb(1)*(w-z),(w-1)*jb(z)),
                           div(jb(w)*(z-1),(w-1)*jb(z))])
                    assert len(Z)==2 and Z[0]
                    factor=mul([0,1],Z)
                    bounds=(5,3,7)

                def get(x):
                    aff=affine(x)[2:]
                    if not same:
                        def lift(f):
                            u0,u1,u2=f
                            return add(mul([u0,u1],A),mul([u2],N))
                        F,H3,H2,L4,V=map(lift,aff)
                        E=add(mul([0,1],N,L4),mul(N,H2),mul([0,1],A,H3))
                        M=add(mul(N,V),mul([0,z-1],A,H3))
                    else:
                        F,H3,H2,L4,V=[red(f[:2]) for f in aff]
                        x0=div((x-1)*(x-w),(z-1)*(z-w))
                        E=add(mul([0,1],Z,L4),mul(Z,H2),mul([0,1],H3),
                              mul(Z,[-x0],BB))
                        M=add(mul(Z,V),mul([0,z-1],H3))
                    return F,E,M

                F,E,M=[interp(*fs) for fs in zip(get(0),get(1),get(2))]
                q0,q1,q2=[exactdiv(r,factor) for r in
                          (res2(F,E),res2(F,M),res2(E,M))]
                quotients=(q0,q1,q2)
                values=[]
                for i,k in ((0,1),(0,2),(1,2)):
                    values.append(sylvester(quotients[i],bounds[i],
                                            quotients[k],bounds[k]))
                good=next((i for i,v in enumerate(values) if v),None)
                assert good == 0
                sums[same,j].append(values[good])
                modes[same,j][good]+=1
    assert [len(sums[same,j]) for j in (16,17) for same in (False,True)]==[240,60]*2
    assert [len(onsets[j]) for j in (16,17)]==[240,240]
    result=tuple((prod(onsets[j])%p,prod(sums[False,j])%p,
                  prod(sums[True,j])%p) for j in (16,17))
    if expected is not None:
        assert result==expected
    print(f"EXACT: {p}, 240/60 full cases per order: {result}; chosen pairs {modes}")


run(1619,((1332,709,316),(1573,850,316)))
run(1627,((1120,357,628),(722,156,628)))
