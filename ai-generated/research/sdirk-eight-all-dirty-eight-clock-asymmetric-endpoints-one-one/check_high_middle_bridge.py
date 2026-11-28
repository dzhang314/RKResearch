#!/usr/bin/env python3
"""Sharp two-ended rank and a finite projection when both fourths cross."""
from itertools import product
from arithmetic_high_regular import fold, sign_pair, project, deg, C0, u, v, h, ell, a, Rsites, rres, gu, strip, P, Q, T, R, top
from check_other_star_rank import primitive
from flint import nmod_poly
from sympy import cancel, expand, integrate, interpolate, Rational, Poly, symbols

def scalar(w,x):
    k=1+2*w-w*w
    f=(w-2)*(4*w*w+w-2)
    q=w**5-6*w**4+8*w**3+8*w*w-3*w-2
    D=-2+w+4*w*w-w**3
    K=k*f+q*x
    G=(w-2)*(w-1)**2*x**3-3*w*(w-2)*(2*w-1)*x*x+3*(w-1)*(w*w+3*w-2)*x+f
    return K,G,q,k,D,f

def verify():
    w,x=symbols('w x')
    K,G,q,k,D,f=scalar(w,x)
    tap=-k*(4*w**3-12*w*w+3*w+2)/D
    T=interpolate([(0,Rational(1,2)),(w,k/2),(2*w,tap/2)],x)
    F=integrate(T,x);F-=F.subs(x,-1)
    Q=1+K/(3*k*D)
    assert cancel(Poly(T,x).nth(2)-(w-2)*(w-1)**2/(2*D))==0
    assert expand(q-k*D-2*w**3)==0
    assert cancel(F-Q*T + (w-2)*(w-1)**2*w**3*x*(x-w)*(x-2*w)/(3*k*D**2))==0
    assert cancel(6*D*(F-T)-G)==0
    # Common zero of the two primitive reads is forbidden at every new fourth,
    # not a denominator assumed nonzero based on a generic degree.
    from sympy import gcd
    assert gcd(f,q)==1
    C=2*w**3-8*w*w+w+2
    P=w**5-9*w**4+14*w**3+16*w*w-6*w-4
    assert expand(w*q+k*f-(w-1)*P)==0
    assert expand(2*w*q+k*f+D*C)==0
    X=cancel((F-T).subs(x,-k*f/q))
    num,den=X.as_numer_denom()
    un=lambda F:Poly(F,w,domain='QQ').monic()
    assert un(num)==un(w**3*(w-2)**2*(w-1)**3*(4*w*w+w-2)*C*P)
    assert un(den)==un(D*q**3)
    print('exact arithmetic cubic, bound, and two-equation common zero guard',flush=True)

def true_cross(role):
    D=1 if role=='A2' else 2
    assert role in ('A2','A3')
    d,rd=Rsites[D],rres[D]
    Ku,Gu,_,ku,*_=scalar(u,d-a)
    Kv,Gv,_,kv,*_=scalar(v,2*h)
    F=kv*Gv*ell(d)*Ku-2*rd*ku*Gu*ell(a)*Kv
    assert F and strip(F.d,gu).is_constant()
    X=strip(F.n,gu)
    E,O=sign_pair(X)
    H,P,Q=C0.gens()
    N=E**2-(P**2-4*Q)*O**2
    assert N
    return X,N

def one_cross(role,side):
    idx=1 if role=='A2' else 2
    d,rd=Rsites[idx],rres[idx]
    if side=='front':
        K,G,q,k,*_=scalar(u,d-a)
        c=rd*k*G; b=2*ell(d)*K
    else:
        assert side=='rear'
        K,G,q,k,*_=scalar(v,2*h)
        c=k*G; b=4*ell(a)*K
    left=lambda k:c*top(P,k)-b*top(R,k)
    right=lambda k:c*top(Q,k)-b*top(T,k)
    F=left(1)*right(2)-left(2)*right(1)
    assert F and strip(F.d,gu).is_constant()
    X=strip(F.n,gu)
    E,O=sign_pair(X)
    H,P0,Q0=C0.gens()
    N=E**2-(P0**2-4*Q0)*O**2
    return X,N

def at(T,h,p,q,prime):
    return sum(v*pow(h,i,prime)*pow(p,j,prime)*pow(q,k,prime) for (i,j,k),v in T.items())%prime

def as_h(T,p,q,prime):
    V=[0]*(max(i for i,j,k in T)+1)
    for (i,j,k),val in T.items():
        V[i]=(V[i]+val*pow(p,j,prime)*pow(q,k,prime))%prime
    return nmod_poly(V,prime)

def check(U,W,C,role):
    N=primitive(C)
    V=primitive(U);W=primitive(W)
    for t in (11,13,17,19,23,29,31,37,41):
        for r,s in product(range(2,t-1),repeat=2):
            if r>=s:continue
            p,q=(r+s)%t,r*s%t
            if at(W,0,p,q,t):continue
            u=as_h(V,p,q,t)
            if u.degree()!=deg(U)[0]:continue
            c=as_h(N,p,q,t)
            if c and u.gcd(c).degree()==0:
                print('high factor not divided by exact cross projection',role,t,(p,q),(r,s),
                      'degrees',(u.degree(),c.degree()),flush=True)
                return
    raise AssertionError(role)

if __name__=='__main__':
    verify()
    U,V=fold();_,_,I,gs,W=project()
    for phase in ('A2','A3'):
        X,N=true_cross(phase);d=deg(N)
        check(U,W,N,phase)
        dp=6*d[1]+8*d[0];dq=6*d[2]+5*d[0]
        print('cross',phase,'row/Norm shape',deg(X),d,'p-degree bound',53*(dp+dq),flush=True)
    for phase,side in product(('A2','A3'),('front','rear')):
        X,N=one_cross(phase,side);d=deg(N)
        check(U,W,N,(phase,side))
        dp=6*d[1]+8*d[0];dq=6*d[2]+5*d[0]
        print('one cross',phase,side,'row/Norm shape',deg(X),d,'p-degree bound',53*(dp+dq),flush=True)
