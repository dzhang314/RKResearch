"""Literal third/fourth off-row scalars, without any tableau-dependent old geometry."""
from sympy import Poly, QQ, Rational as Q, cancel, expand, prod, symbols

x,t,h=symbols("x t h")
q,r,s,u=Q(1),Q(1,7),Q(3,7),Q(6,7)


def J(P,y):
    return sum(b*y**(i+1)/(i+1)for (i,),b in Poly(expand(P),x).terms())


def card(xs):
    return [prod((x-v)/(u-v)for v in xs if u!=v)for u in xs]


def E(p,k):
    return Poly(p,x).nth(k)


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def scalar_rows():
    g_s=s**3*(2*r-s)/(r**3*(2*s-r))
    A_r=[J(C,r)for C in card([0,q,r])]
    col=A_r[1]
    D3=dot(A_r,[0,q**3,r**3])-r**4/4
    A_s=[J(C,s)+D3*g_s*E(C,3)for C in card([0,q,r,s])]
    assert A_s[1]==col*g_s
    K4a=dot(A_r,[0,q**4,r**4])-r**5/5
    K4b=(dot(A_s,[0,q**4,r**4,s**4])-s**5/5)/g_s
    K4=K4a+(t-r)*(K4b-K4a)/(s-r)
    R0a=A_r[2]
    R0b=(A_s[2]+g_s*A_s[3])/g_s
    R0=R0a+(t-r)*(R0b-R0a)/(s-r)
    P=x*(x-r)*(x-s)*(x-t)
    V=cancel(col*P.subs(x,q)+D3*(r+s+t)-K4)
    U=J(P,t)
    assert cancel(V+(7*t+12)/1008420)==0
    assert cancel(U+t**3*(147*t*t-140*t+30)/2940)==0
    C=x*(x-q)*(x-r)*(x-s)
    G=expand(dot(card([0,q,r,s]),[0,0,1,g_s]))
    mark=(J(G,t)+h*(D3*E(G,3)-R0))*C.subs(x,t)+(h-G.subs(x,t))*(J(C,t)+h*(K4-D3*(q+r+s)))
    f=cancel(mark.subs(h,U/V))
    assert cancel(f+Q(12,5)*(t-1)*(7*t-6)**2*(7*t-3)**2*(7*t-1)**2*t**4/(7*t+12)**2)==0
    assert Poly(U,t,domain=QQ).gcd(Poly(V,t,domain=QQ)).degree()==0
    g_u=cancel((U/V).subs(t,u))
    assert (g_s,g_u)==(Q(-27,5),Q(216))
    A_u=[J(C,u)+g_u*(D3*E(C,3)+K4.subs(t,u)*E(C,4))for C in card([0,q,r,s,u])]
    assert A_u[1]==col*g_u
    assert dot(A_u,[0,0,1,g_s,g_u])==g_u*R0.subs(t,u)
    return dict(locals(),q=q,r=r,s=s,u=u)
