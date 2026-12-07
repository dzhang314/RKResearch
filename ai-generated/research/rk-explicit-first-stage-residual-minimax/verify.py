#!/usr/bin/env python3
"""Exact coefficient-basis replay of explicit-first stage-residual results."""
from functools import lru_cache
from itertools import product
import sympy as S
Q=S.Rational; M=S.Matrix
t,x,b,zeta=S.symbols('t x b zeta')
one=S.Poly(1,t)

def check(a,b=0):
    assert S.cancel(a-b)==0,(a,b)
def matcheck(A,B):
    assert A.shape==B.shape
    for a,b in zip(A,B):check(a,b)

# Removed-mass Gram projection, including critical kernel.
for q in range(13):
    N=q+1;H=M(N,N,lambda i,j:Q(1,i+j+1));J=H.inv()
    e=M([1]+[0]*q); f=M([[1-zeta]+[1]*q])
    k=J*e;G=H-b*e*e.T
    check((e.T*k)[0],N*N);check(sum(k),(-1)**q*N)
    Jb=J+b*k*k.T/(1-b*N*N)
    matcheck(G*Jb,S.eye(N))
    check((f*Jb*f.T)[0],N*N-1+((-1)**q-N*zeta)**2/(1-b*N*N))
    matcheck(G.subs(b,Q(1,N*N))*k,S.zeros(N,1))
    check((f*k)[0],N*((-1)**q-N*zeta))
    # Even principal residual (10a-d), direct enlarged Gram projection.
    D=1-b*N*N; C=S.binomial(2*N,N); rr=S.Symbol('rr')
    cc=M([Q(1,N+j+1) for j in range(N)])
    m=(-Jb*cc).col_join(M([1]))
    LL=S.Poly(S.legendre(N,2*t-1),t)
    expect=M([LL.nth(j)/C for j in range(N+1)])+b*(-1)**N/(C*D)*k.col_join(M([0]))
    matcheck(m,expect)
    Gbig=G.row_join(cc).col_join(cc.T.row_join(M([[(1+rr)/(2*N+1)]])))
    matcheck((Gbig*m)[:N,:],S.zeros(N,1))
    check((m.T*Gbig*m)[0],(1/C**2+rr)/(2*N+1)-b/(C**2*D))
    check((f.row_join(M([[1]]))*m)[0],(1-b*N*(N+1)-(-1)**N*zeta)/(C*D))
print('removed-mass Gram and even principal extension: q=0..12')

@lru_cache(None)
def trees(m):
    if m==1:return ((),)
    cs=[(j,u) for j in range(1,m) for u in trees(j)]
    r=[]
    def go(k,i,acc):
        if not k:r.append(tuple(acc));return
        for l in range(i,len(cs)):
            j,u=cs[l]
            if j>k:break
            go(k-j,l,acc+[u])
    go(m-1,0,[])
    return tuple(r)
@lru_cache(None)
def size(u):return 1+sum(size(v) for v in u)
@lru_cache(None)
def fac(u):return size(u)*S.prod(fac(v) for v in u)

# Degree n+1 Lobatto node algebra, no individual algebraic roots needed.
paid=0;adjoint=0;negative=0
for n in range(1,13):
    L=[S.Poly(S.legendre(j,2*t-1),t) for j in range(n+1)]
    P=S.Poly(t*(t-1)*L[n].diff().as_expr(),t)
    check(P.diff().as_expr(),n*(n+1)*L[n].as_expr())
    pi=P.monic()
    def red(g):return S.rem(S.Poly(g,t),pi)
    def integ(g,end):
        f=S.Poly(g,t).integrate()
        return f.eval(end)-f.eval(0)
    def quad(g):return integ(red(g),1)
    A=M(n+1,n+1,lambda i,j:red(t**(j+1)).nth(i)/(j+1))
    ell=S.ones(1,n+1);ellI=S.ones(1,n)
    AI=A[1:,1:]
    assert AI.det()!=0
    assert all(v==0 for v in A[0,:])
    for k in range(2*n):check(quad(t**k),Q(1,k+1))
    E=quad((t-Q(1,2))**(2*n))-Q(1,2**(2*n)*(2*n+1))
    assert E>0
    check((2*n+1)*quad(t**(2*n))-1,Q(n+1,n*S.binomial(2*n,n)**2))
    check(quad((t-Q(1,2))**(2*n+1)))
    for i,j in product(range(n+1),repeat=2):
        if i!=j:check(quad(L[i]*L[j]))
    l0=S.Poly((1-t)*L[n].diff().as_expr()/L[n].diff().eval(0),t)
    check(quad(l0),Q(1,n*(n+1)))
    check(quad(l0.as_expr().subs(t,1-t)),Q(1,n*(n+1)))
    H=M(n,n,lambda i,j:quad(t**(i+j+2)))
    check((ellI*H.inv()*ellI.T)[0],n*(n+1))
    # B(2n), C(n+1), D(n-1) as exact node-algebra pairings.
    for k in range(1,n):
        for j in range(n+1):
            check(quad(t**(k-1)*t**(j+1)/(j+1)),quad((1-t**k)*t**j/k))
            adjoint+=1
    if n<=4:
        @lru_cache(None)
        def phi(T):
            p=one
            for u in T:
                ub=phi(u).integrate()
                p=red(p*(ub-ub.eval(0)))
            return p
        for m in range(1,2*n+1):
            for T in trees(m):check(quad(phi(T)),1/fac(T));paid+=1
        # Check unpaid next bush directly.
        assert quad(t**(2*n))!=Q(1,2*n+1)

    Ds=[]
    for m in range(n+1):
        coeff=[S.factorial(m+j)/(S.factorial(j)*S.factorial(m-j)) for j in range(m+1)]
        Ds.append(sum(co*x**(m-j) for j,co in enumerate(coeff)))
        for j in range(m+1):
            root=S.Poly(S.diff(L[m].as_expr(),t,j),t)
            check(root.eval(1),coeff[j]);check(root.eval(0),(-1)**(m+j)*coeff[j])
        if m>=2:check(Ds[m],(4*m-2)*Ds[m-1]+x*x*Ds[m-2])
    D=Ds[n];Dm=Ds[n-1]
    check(D*Dm.subs(x,-x)-D.subs(x,-x)*Dm,2*(-1)**(n-1)*x**(2*n-1))
    # Formula (16) defines a row, verified as the actual resolvent by
    # multiplying (I+x A), not by computing the same finite inverse.
    basis=M(n+1,n+1,lambda i,j:L[j].nth(i))
    vals=M([[S.cancel(1-(-1)**m/x**m*(Ds[m].subs(x,-x)-D.subs(x,-x)*Ds[m]/D))
             for m in range(n+1)]])
    Lam=(vals*basis.inv()).applyfunc(S.cancel)
    matcheck(Lam*(S.eye(n+1)+x*A),ell)
    check(vals[0],D.subs(x,-x)/D);check(vals[n],1)
    check(vals[n-1],1-2*x**n/D)
    p0=(Lam*M([l0.nth(i) for i in range(n+1)]))[0]
    check((-1)**n*p0,x*(x**n-(-1)**n*D.subs(x,-x))/(n*(n+1)*D))
    aa=[S.factorial(n+j)/(S.factorial(j)*S.factorial(n-j)) for j in range(n+1)]+[0]
    for m,sgn in [(n,1),(n-1,-1)]:
        u=vals[m]-(-1)**m*p0
        num=sum((aa[j]+sgn*(-1)**(j+1)*aa[j+1]/aa[1])*x**(n-j) for j in range(1,n+1))
        assert all(co>0 for co in S.Poly(num,x).all_coeffs())
        check(u,num/D)
    # Independently confirm exact squared-radius gap with nonnegative
    # polynomial coefficients for all these finite replay sizes.
    row=Lam[:,1:]
    gap=S.cancel((row*H.inv()*(ellI-row).T)[0]*D**2)
    assert all(co>=0 for co in S.Poly(gap,x).all_coeffs())
    if n>=3:
        g=L[n]-L[n-1]+2*(-1)**n*L[1]
        check(g.eval(0));check(integ(g,1))
        tau=S.Symbol('tau')
        gc=S.Poly(g.as_expr().subs(t,tau+Q(1,2)),tau)
        ac,bc=gc.nth(n),gc.nth(n-1)
        assert ac*bc<0
        G=g.integrate()-g.integrate().eval(0)
        val=quad(g*G)
        check(val,E*ac*bc*(Q(1,n)+Q(1,n+1)))
        assert val<0;negative+=1
    print('Lobatto IIIA stages',n+1,'Gram norm squared',n*(n+1),'midpoint bound PASS')
print('paid exact tree conditions n=1..4',paid,'D pairings n=1..12',adjoint,
      'nonaccretive witnesses',negative)

# Explicit-first low-stage concrete examples, independently exact.
gam=1-1/S.sqrt(2)
examples={
    'trapezoid':(M([[0,0],[Q(1,2),Q(1,2)]]),M([Q(1,2),Q(1,2)])),
    'TRBDF2':(M([[0,0,0],[gam,gam,0],[(1-gam)/2,(1-gam)/2,gam]]),
              M([(1-gam)/2,(1-gam)/2,gam]))
}
for name,(A,bv) in examples.items():
    s=A.rows
    B=S.diag(*bv[1:]);a=A[1:,0];AI=A[1:,1:];bi=bv[1:,:]
    ell=bi.T*AI.inv();ell=ell.applyfunc(S.simplify)
    theta=S.simplify(bv[0]-(ell*a)[0]);zeta0=S.simplify(1-sum(ell))
    check(theta);check(zeta0);check(sum(bv),1)
    check((bv.T*A*S.ones(s,1))[0],Q(1,2))
    Rin=S.simplify(zeta0-(ell*AI.inv()*a)[0])
    check(Rin,-1 if name=='trapezoid' else 0)
    norm2=S.simplify((ell*B.inv()*ell.T)[0])
    assert S.simplify(norm2-1/(1-bv[0]))>=0
    print(name,'Rinf',Rin,'active norm squared',norm2)
print('PASS')
