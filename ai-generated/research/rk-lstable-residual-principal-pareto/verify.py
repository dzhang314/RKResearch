#!/usr/bin/env python3
"""Exact polynomial-coordinate replay of L-stable residual/principal frontier.

All node polynomials, quadrature moments, coefficient matrices and tree weights
are rational for rational d. No individual algebraic node approximation is
needed. The all-order arguments are in README.md.
"""
from functools import lru_cache
from itertools import product
import sympy as S
Q=S.Rational
M=S.Matrix
t=S.Symbol('t')

def check(a,b=0):assert S.cancel(a-b)==0,(a,b)
def matcheck(A,B):
    assert A.shape==B.shape
    for a,b in zip(A,B):check(a,b)
def ip(H,u,v):return (u.T*H*v)[0]

@lru_cache(None)
def orth(n):
    if n==0:return S.Poly(1,t)
    mu=lambda k:Q(1,(k+1)*(k+2))
    H=M(n,n,lambda i,j:mu(i+j))
    a=H.inv()*M([-mu(n+j) for j in range(n)])
    p=S.Poly(t**n+sum(a[i]*t**i for i in range(n)),t)
    for j in range(n):
        check(S.integrate((1-t)*p.as_expr()*t**j,(t,0,1)))
    return p

def int_poly(p):
    p=S.Poly(p,t).integrate()
    return p.eval(1)-p.eval(0)

def qrule(pi):
    @lru_cache(None)
    def m(k):return int_poly(S.rem(S.Poly(t**k,t),pi))
    return m

def frontier_rule(N,d):
    C=S.binomial(2*N,N)
    tau=d/(C*(2*N+1)*int_poly((1-t)*orth(N-1).as_expr()**2))
    q=orth(N)+tau*orth(N-1)
    pi=S.Poly((t-1)*q.as_expr(),t)
    assert pi.gcd(pi.diff()).degree()==0
    tau0=-orth(N).eval(0)/orth(N-1).eval(0)
    d0=Q(N+1,N*C)
    if d<d0:
        assert 0<tau<tau0 and q.count_roots(0,1)==N
    elif d==d0:
        check(tau,tau0);check(q.eval(0))
        assert S.div(q,S.Poly(t,t))[1].is_zero
        q0=S.div(q,S.Poly(t,t))[0]
        if N>1:assert q0.count_roots(0,1)==N-1
    else:
        assert tau>tau0 and q.count_roots(-S.oo,0)==1
        if N>1:assert q.count_roots(0,1)==N-1
    m=qrule(pi)
    for k in range(2*N):check(m(k),Q(1,k+1))
    E=m(2*N)-Q(1,2*N+1)
    check(E,d/(C*(2*N+1)));assert E>0
    bs=int_poly(q)/q.eval(1)
    assert bs>0
    return pi,m,bs,E

def complete(N,pi,m,bs):
    s=pi.degree()
    H=M(s,s,lambda i,j:m(i+j))
    # For a mixture this Gram need not have only a corner excess,
    # but all its leading principal minors are exact positive.
    assert all(H[:i,:i].det()>0 for i in range(1,s+1))
    e0=M([1]+[0]*(s-1));L=S.ones(1,s);b=e0.T*H
    V=S.eye(s)[:,:N]
    Pv=V*(V.T*H*V).inv()*V.T*H; Pw=S.eye(s)-Pv
    J=S.zeros(s)
    for j in range(N):J[j+1,j]=Q(1,j+1)
    Im=J*Pv
    T=Pv*Im;C=Pw*Im
    Hi=H.inv()
    adj=lambda X:Hi*X.T*H
    matcheck(Pv*Pv,Pv);matcheck(adj(Pv),Pv)
    matcheck(T+adj(T),e0*b)
    k=Hi*L.T;w=Pw*k;u=C*Pv*k
    check(ip(H,w,u),Q(1,2))
    ww=ip(H,w,w);assert ww>0
    alpha=1/(2*ww);v=u-alpha*w
    check(ip(H,w,v))
    Sk=(v*w.T*H-w*v.T*H)/ww
    matcheck(adj(Sk),-Sk);matcheck(Sk*w,v)
    D=alpha*Pw-Sk
    A=T-adj(C)+C+D
    matcheck(adj(A)*k,e0);matcheck(L*A,b)
    matcheck(A+adj(A)-e0*b,2*alpha*Pw)
    for j in range(N):
        ej=S.eye(s)[:,j];ej1=S.eye(s)[:,j+1]
        matcheck(A*ej,ej1/(j+1))
        matcheck(adj(A)*ej,(e0-ej1)/(j+1))
    assert A.det()!=0
    check((b*A.inv()*e0)[0],1)
    norm2=(L*Hi*L.T)[0]
    check(norm2,1/bs)
    Cn=S.binomial(2*N,N)
    rstar=(2*N+1)*m(2*N)-1
    tall=S.factorial(2*N+1)*(b*A**(2*N)*e0)[0]-1
    check(tall,(-1)**N*Cn*rstar)
    new=adj(A)**N*e0*S.factorial(N)
    matcheck(new,sum_vec([(-1)**j*S.binomial(N,j)*S.eye(s)[:,j] for j in range(N+1)]))
    low=N*N+Q(2*N+1)/(1+Cn**2*rstar)
    assert norm2>=low
    if s==N+1:check(norm2,low)
    return A,b,H,rstar,tall,norm2,bool(Sk!=S.zeros(s))

def sum_vec(xs):
    a=S.zeros(xs[0].rows,1)
    for b in xs:a+=b
    return a

@lru_cache(None)
def trees(n):
    if n==1:return ((),)
    choices=[(k,u) for k in range(1,n) for u in trees(k)]
    acc=[]
    def go(rem,j,cs):
        if not rem:acc.append(tuple(cs));return
        for i in range(j,len(choices)):
            k,u=choices[i]
            if k>rem:break
            go(rem-k,i,cs+[u])
    go(n-1,0,[])
    return tuple(acc)
@lru_cache(None)
def size(u):return 1+sum(size(v) for v in u)
@lru_cache(None)
def factorial(u):return size(u)*S.prod(factorial(v) for v in u)

def check_trees(pi,A,b,p,delta=None):
    s=pi.degree();paid=0;principal=0
    def pol(v):return S.Poly(sum(v[j]*t**j for j in range(s)),t)
    def vec(f):return M([f.nth(j) for j in range(s)])
    @lru_cache(None)
    def phi(T):
        f=S.Poly(1,t)
        for u in T:
            f=S.rem(f*pol(A*phi(u)),pi)
        return vec(f)
    for j in range(1,p+1):
        for T in trees(j):
            check((b*phi(T))[0],1/factorial(T));paid+=1
    errs=[]
    if delta is not None:
        for T in trees(p+1):
            errs.append(factorial(T)*(b*phi(T))[0]-1);principal+=1
        check(max(map(abs,errs)),delta)
    return paid,principal

def main():
    paid=principal=even=odd=mixtures=skew=0
    for N in range(1,13):
        C=S.binomial(2*N,N);d0=Q(N+1,N*C)
        for mult in (Q(1,4),Q(1),Q(4),Q(2**20)):
            d=mult*d0
            pi,m,bs,E=frontier_rule(N,d)
            A,b,H,rstar,tall,n2,sk=complete(N,pi,m,bs)
            check(n2,N*N+Q(2*N+1)/(1+C*d))
            assert not sk
            check(abs(tall),d);check(rstar,d/C)
            if mult<=1:assert n2>=N*(N+1)
            else:assert n2<N*(N+1)
            if mult==1:check(bs,Q(1,N*(N+1)))
            if N<=4 or (N==5 and mult==1):
                u,v=check_trees(pi,A,b,2*N,d)
                paid+=u;principal+=v
            even+=1
        # Distinct positive quadratures with the shared endpoint: exact
        # mixture also tests the general W dimension>1 skew block.
        if N<=5:
            pi1,m1,bs1,_=frontier_rule(N,d0/2)
            pi2,m2,bs2,_=frontier_rule(N,d0*2)
            check(pi1.gcd(pi2).as_expr(),t-1)
            pi=S.div(pi1*pi2,S.Poly(t-1,t))[0]
            m=lambda j:(m1(j)+m2(j))/2
            A,b,H,rstar,tall,n2,sk=complete(N,pi,m,(bs1+bs2)/2)
            mixtures+=1;skew+=sk
            if N<=3:
                u,v=check_trees(pi,A,b,2*N)
                paid+=u
        # Odd right Radau collocation, degree N node polynomial.
        pi=S.Poly((t-1)*orth(N-1).as_expr(),t)
        m=qrule(pi);H=M(N,N,lambda i,j:m(i+j))
        J=M(N,N,lambda i,j:S.rem(S.Poly(t**(j+1),t),pi).nth(i)/(j+1))
        e0=M([1]+[0]*(N-1));b=e0.T*H;L=S.ones(1,N)
        for j in range(2*N-1):check(m(j),Q(1,j+1))
        E=m(2*N-1)-Q(1,2*N)
        assert E>0
        e=M([0]*(N-1)+[1])
        matcheck(H*J+J.T*H-b.T*b,2*E/N*e*e.T)
        matcheck(L*J,b);assert J.det()!=0
        check((L*H.inv()*L.T)[0],N*N)
        check((b*J.inv()*e0)[0],1)
        if N<=4:
            u,v=check_trees(pi,J,b,2*N-1)
            paid+=u
        odd+=1
        print('N',N,'four even frontier points and odd Radau PASS',flush=True)
    for N in range(1,21):
        check(sum((-1)**j*S.binomial(N,j)/S.Integer(N+j+1) for j in range(N+1)),
              S.factorial(N)**2/S.factorial(2*N+1))
    print('even tableaux',even,'odd tableaux',odd,'mixture completions',mixtures,
          'nonzero-skew completions',skew)
    print('exact paid tree checks',paid,'exact principal residual checks',principal)
    print('PASS')

if __name__=='__main__':main()
