#!/usr/bin/env python3
"""Exact divided polynomial resultant, dual coefficient rows, and all exceptions."""
import sympy as s
T,y,b=s.symbols('T y beta'); F=s.Rational
v=lambda i:s.prod(b-j for j in range(2,i+1))
P=T+2*v(2)*T**2+v(3)*T**3+v(4)*T**4/6+v(5)*T**5/120
J=lambda p:s.integrate(p,T)
G=J(P)
Q=s.expand(G-T*P/6)
U,V=map(s.cancel,[P/T,Q/T])
assert s.factor(s.resultant(U,V,T))==(
    (b-4)*(b-3)**2*(b-2)**3*(b+1)**3*(b+2)**2*(b+3)/2799360000)
Z=s.cancel(T*(U.subs(T,y)*V-V.subs(T,y)*U)/(T-y))
assert s.degree(Z,T)<=4 and s.degree(Z,y)<=3
assert s.expand(Z.subs(y,0)-V)==0
weights=[0,30*(b-1),-60,180/v(2),-720/v(3),3600/v(4),-21600/v(5)]
def phi(Fn, bb=None):
    q=s.Poly(s.cancel(Fn),T)
    a=[k if bb is None or isinstance(k,int) else k.subs(b,bb) for k in weights]
    return s.cancel(sum(q.nth(i)*a[i] for i in range(7)))
assert [phi(H) for H in [P,T*P,G]]==[0,0,0]
assert s.expand(phi(Z)-(b+1)*(y-1)**2)==0
assert s.expand(phi(J(Z))-(y-1)**3)==0
for bb,k in [(-1,3),(-2,2),(-3,1)]:
    Pp,Qp,Gp=[H.subs(b,bb) for H in [P,Q,G]]
    D=s.Poly(s.gcd(s.cancel(Pp/T),s.cancel(Qp/T)),T).monic().as_expr()
    assert s.expand(D-(T-1)**k)==0
    if bb in [-1,-2]:
        for H in [Pp,T*Pp,Gp]:
            assert s.rem(H,(T-1)**2,T)==0
    else:
        assert all(phi(H/(T-1),bb)==0 for H in [Pp,Qp])
        zp=s.cancel(Z.subs(b,bb)/(y-1))
        assert s.expand(phi(zp,bb)+2*(y-1))==0
        assert s.expand(phi(J(zp),bb)-(y-1)**2)==0
        assert s.expand(zp.subs(y,0)+Qp/T)==0
print('exact resultant and both global dual identities')
print('two repeated-root fibres, simple exceptional fibre, regular y=0')
