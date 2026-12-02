#!/usr/bin/env python3
"""Exact rational and polar tests for the constant-cubic retapped flag."""
from sympy import CRootOf, Poly, QQ, Rational as Q, cancel, prod, resultant, symbols

x,r,t,H=symbols("x r t H")
D=r*r-4*r+1
F=r*r-3*r+1
E=5*r*r-14*r+5
za=-r*(r+1)/D
ha=r**3*(r-2)*(r+1)**2*E/(6*D**4)


def assert0(z):
    assert cancel(z)==0


def card(nodes):
    return [prod((x-v)/(u-v)for v in nodes if u!=v)for u in nodes]


def J(p,v):
    return sum(a*v**(i+1)/(i+1)for (i,),a in Poly(p,x).terms())


def at(p,k):
    return Poly(p,x).nth(k)


def dot(a,b):
    return sum(u*v for u,v in zip(a,b))


def interp(u,v):
    return cancel(sum(y*f.subs(x,t)for y,f in zip(v,card(u))))


def field(f):
    p=Poly(f,r,domain=QQ)
    assert p.is_irreducible
    a=CRootOf(p.as_expr(),0)
    K=QQ.algebraic_field(a)
    return lambda g,var=t:Poly(g.subs(r,a),var,domain=K)


def first_three():
    h2=r**3*(2-r)/(6*(2*r-1))
    A1=[Q(1,2)]*2
    A2=[cancel(J(p,r)+h2*at(p,2))for p in card([0,1,r])]
    assert0(dot(A2,[0,1,r**3])-r**4/4-Q(3,2)*h2)
    T4=interp([1,r],[Q(9,5),(dot(A2,[0,1,r**4])-r**5/5)/h2])
    R0=interp([1,r],[Q(1,2),dot(A2,[0,Q(1,6),h2])/h2])
    K=lambda p:cancel(at(p,2)+Q(3,2)*at(p,3)+T4*at(p,4))
    C=x*(x-1)*(x-r)
    P=C*(x-t)
    U,V=-J(P,t),K(P)
    Vn=4*r**2*t+r**2-13*r*t+r+4*t
    assert0(V-Vn/(10*(r-2)))
    assert0(U+t**3*(5*r*t-10*r-3*t**2+5*t)/60)
    G=cancel(dot(card([0,1,r]),[0,Q(1,6),h2]))
    mark=(J(G,t)+H*(K(G)-R0))*C.subs(x,t)+(H-G.subs(x,t))*(J(C,t)+H*K(C))
    assert0(mark.subs(H,U/V)+t**4*(r-t)**2*(t-1)**2*(D*t+r*r+r)**2/(2*(2*r-1)*Vn**2))
    assert0(resultant(U,Vn,t)-3*r**4*(r+1)**3*(2*r-5)*(5*r-2)*F/10)
    for v,u in ((-1,0),(Q(5,2),Q(5,2)),(Q(2,5),1)):
        assert Poly(Vn.subs(r,v),t,domain=QQ).monic()==Poly(t-u,t,domain=QQ)
    fl=field(F)
    assert fl(Vn).monic()==fl(t-r-1)
    assert fl(U).eval(-fl(t-r-1).nth(0))==0
    assert fl(mark.subs(t,r+1),H)==fl((Q(1,2)-r)*(H-5*(r-1)/6)**2,H)
    assert fl(za-r-1,H).is_zero
    assert fl(ha-5*(r-1)/6,H).is_zero
    assert0((U/V).subs(t,za)-ha)
    assert0(Vn.subs(t,za)+3*r*(r+1)*F/D)
    print("Exact third scalar and marked factor; both real third-polar embeddings give the same live formula.",flush=True)
    return locals()


def next_polar(v):
    h2,A1,A2,T4,R0,K=(v[k]for k in ("h2","A1","A2","T4","R0","K"))
    A3=[cancel(J(p,za)+ha*at(p,2)+ha*Q(3,2)*at(p,3))for p in card([0,1,r,za])]
    xs=[0,1,r,za]
    hs=[0,Q(1,6),h2,ha]
    rows=[A1,A2,A3]
    T5=interp([1,r,za],[cancel((dot(A,[u**5 for u in xs])-y**6/6)/w)
                        for A,y,w in zip(rows,[Q(1),r,za],hs[1:])])
    R1=interp([1,r,za],[cancel(dot(A,[u*h for u,h in zip(xs,hs)])/w)
                        for A,w in zip(rows,hs[1:])])
    KK=lambda p:cancel(K(p)+T5*at(p,5))
    G=cancel(dot(card(xs),hs))
    C=x*(x-1)*(x-r)*(x-za)
    U,V=-J(C*(x-t),t),KK(C*(x-t))
    Vn=cancel(V*10*(r-2)*D*E)
    assert Poly(Vn,t,r,domain=QQ).total_degree()<=8
    # The centered literal second mark does not depend on its own value at self.
    R=J((x-t)*G,t)+H*(KK((x-t)*G)-R1+t*R0)
    assert0(R.subs(H,U/V)+t**3*(r-t)*(t-1)*(D*t+r*r+r)**3/(6*(2*r-1)*Vn))
    P1=7*r*r-22*r+7
    P2=r**3-4*r*r+6*r-7
    P3=7*r**3-6*r*r+4*r-1
    assert0(resultant(U,Vn,t)+2*r**10*(r-2)**3*(r+1)**8*(2*r-1)**3*D*F*P1**2*P2*P3/45)
    for f,clock in ((F,za),(P1,za),(P2,r),(P3,Q(1))):
        fl=field(f)
        assert fl(U).gcd(fl(Vn))==fl(t-clock)
    print("The regular centered fourth mark has only collisions; all four remaining original scalar-polar gcds collide.",flush=True)


if __name__=="__main__":
    next_polar(first_three())
