"""Strict SDIRK, order ten, 15 stages. Two-zero branch, characteristic zero.
No solver, random numbers or third-party modules; reduction at a split prime.
"""
import itertools as it
def audit(q=269, detail=True):
    assert __debug__, "Run without -O"
    assert q>10 and all(q%j for j in range(2,q))
    roots=[j for j in range(q) if (63*(2*j-1)**5-70*(2*j-1)**3+15*(2*j-1))%q==0]
    assert len(roots)==5
    def inv(a): return pow(a,-1,q)
    def prod(*a):
        z=[1]
        for x in a:
            r=[0]*(len(z)+len(x)-1)
            for i,u in enumerate(z):
                for j,v in enumerate(x): r[i+j]=(r[i+j]+u*v)%q
            z=r
        return z
    def ev(P,u): return sum(a*pow(u,i,q) for i,a in enumerate(P))%q
    def integ(P,u): return sum(a*pow(u,i+1,q)*inv(i+1) for i,a in enumerate(P))%q
    def determinant(A):
        A=[row[:] for row in A]; n=len(A); D=1
        for i in range(n):
            for k in range(i,n):
                if A[k][i]%q: break
            if not A[k][i]%q:return 0
            if i!=k: A[i],A[k]=A[k],A[i];D=(-D)%q
            D=D*A[i][i]%q
            for j in range(i+1,n):
                h=A[j][i]*inv(A[i][i])%q
                A[j]=[(y-h*x)%q for x,y in zip(A[i],A[j])]
        return D
    # Fixed-degree Sylvester, ascending coefficients. Sign immaterial.
    def res(P,Q):
        m=len(P)-1;n=len(Q)-1
        return determinant([[0]*j+P+[0]*(n-1-j) for j in range(n)]
                          +[[0]*j+Q+[0]*(m-1-j) for j in range(m)])
    def interp(values):
        L=[0]*len(values)
        for i,x in enumerate(values):
            f=prod(*[[-j,1] for j in range(len(values)) if i!=j])
            L=[(y+u*x*inv(ev(f,i)))%q for y,u in zip(L,f)]
        return L
    # Verify the universal third-row identity coefficient-by-coefficient
    # over the integers via exact evaluations: both sides are linear in the
    # four input coefficients and degree <= 8 in u. This is not a modular
    # or probabilistic identity test.
    for p,x,y,z in ((1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)):
        def P(t): return p+x*t+y*t*t+z*t**3
        for u in range(9):
            K=x-2*p+(y+p)*u+z*u*u
            def k(t):return 1+2*t-t*t
            H=-2+u+4*u*u-u**3
            w=2-u
            assert P(w)-k(u)*p-w*K==w*(w-u)*(y+p+2*z)
            T=4*x-2*y-6*p+(-8*x+5*y-6*z+15*p)*u+(3*x-4*y+7*z-10*p)*u**2+2*(y+2*z+p)*u**3
            assert H*k(u)*P(2*u)-(k(2*u)*H+4*u*u*(3*u-2))*(p*k(u)+2*u*K)==2*u**2*k(u)*T
    def gate(P):
        p,x,y,z=P
        assert p and (y+p+2*z)%q # end and star conditions
        K=[(x-2*p)%q,(y+p)%q,z]
        T=[(4*x-2*y-6*p)%q,(-8*x+5*y-6*z+15*p)%q,
           (3*x-4*y+7*z-10*p)%q,2*(y+2*z+p)%q]
        F=interp([res(T,[(a-p*j*b)%q for a,b in zip(K,[1,2,-1])]) for j in range(4)])
        return F
    if detail:print("q",q, "roots",roots)
    for a,b in it.permutations(roots,2):
        r=prod(*[[-y,1] for y in roots if y not in (a,b)])
        assert integ(prod(r,[-a,1]),a)  # offdiag integral of L5/(x-b) vanishes nowhere at x=a
        g=(integ(r,1)-integ(r,b))*inv(ev(r,b))%q
        assert g
        D=(integ(r,a)-g*ev(r,a))%q
        N=(integ([0]+r,a)-a*g*ev(r,a))%q
        if (a+b-1)%q==0:
            assert not D and N
            if detail:print(a,b,"mirror",g,N)
            continue
        d=N*inv(D)%q
        u0=(d-g)*inv(g)%q
        assert u0
        L=(inv(g)-2)%q
        P=prod(*[[(g-y)%q,g] for y in roots if y not in (a,b)])
        P1=prod(*[[(1-g-y)%q,-g] for y in roots if y not in (a,b)])
        F=gate(P); R=gate(P1)
        # h' = -h/(1+Lh); V=(1+Lh)^3 F_rear(h')
        V=interp([sum(v*(-x)**j*(1+L*x)**(3-j) for j,v in enumerate(R))%q for x in range(4)])
        regular=res(F,V)
        assert regular, ('regular',a,b)
        def k(x):return (1+2*x-x*x)%q
        def H(x):return (-2+x+4*x*x-x**3)%q
        def fixed(w,ratio):
            h=(ev(P,w)*inv(P[0]*ratio)-1)*inv(w)%q
            return ev(V,h)
        u=u0
        fs=[fixed(2-u,k(u)),fixed(2*u,(k(2*u)+4*u*u*(3*u-2)*inv(H(u)))%q),
            fixed(2-u,k(2-u)),fixed(u*inv(2),k(u*inv(2)))]
        assert all(fs), ('silent',a,b,fs)
        if detail:print(a,b,"other",g,D,d,regular,*fs)
if __name__=='__main__':
    if not __debug__: raise RuntimeError("Assertions are required")
    audit()
    audit(1997,False)
    print('all 20 ordered pairs passed at each of 269 and 1997')
