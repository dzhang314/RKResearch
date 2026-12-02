#!/usr/bin/env python3
"""Exact early distinct-height split and literal rational/sqrt(30) causal rows."""
from math import prod
from sympy import Poly,QQ,Rational as Q,expand,resultant,sqrt,symbols
from types import SimpleNamespace

Y=symbols("Y")
x=Poly(Y,Y,domain=QQ)
def rp(a):return Poly(a,Y,domain=QQ)
E3=rp((5*Y-1)*(35*Y*Y-50*Y+17)/175)
M=x*(x-1)*E3
p=rp(Y**3*(Y-1)**2*(Y-Q(4,7))/30).diff().diff()
j=p.integrate()
inv=p.exquo(x).invert(M.exquo(x))
V,W,K=[(f.integrate().exquo(x)*inv).rem(M.exquo(x))for f in (p,x*p,-M)]
C=(M.integrate()+p*K).exquo(M)
B0=(j-p*V).exquo(M)
B1=((x*p).integrate()-p*W).exquo(M)
q2,r2=(x*x*p).div(M)
U=(r2.integrate().exquo(x)*inv).rem(M.exquo(x))
B2=(r2.integrate()-p*U).exquo(M)
def shape():
    assert p.eval(1)==Q(1,35) and p.eval(Q(1,5))==Q(-3,4375)
    k=Q(1,5)
    assert p.eval(k)/p.eval(1)==k**3*(2-k)/(2*k-1)
    assert all(P.eval(1)==0 for P in (j,(x*p).integrate(),M.integrate(),V,W,K,U,r2.integrate()))
    assert [f.degree()for f in (V,W,K,U)]==[1,2,2,3]
    assert V==rp(-17*(Y-1)/15)
    assert W==rp(-(Y-1)*(135*Y-17)/90)
    assert K==rp((Y-1)*(225*Y-221)/225)
    assert U==rp(-(Y-1)*(2625*Y*Y-825*Y+2159)/2625)
    print("Exact proper shape has live primitive rank and a genuinely free unequal-height contact at the first proper label.")

def physical(orient,split_multiple):
    E=QQ.algebraic_field(sqrt(30))
    n=lambda a:E.from_sympy(Q(a))
    Z,I=E.zero,E.one
    X=Poly(Y,Y,domain=E)
    con=lambda t:Poly.from_dict({(0,):t},Y,domain=E)
    def ev(p,t):
        q=Z
        for c in p.rep.to_list():q=q*t+c
        return q
    def lift(p):
        return p.set_domain(E)
    def fit(xs,hs):
        return sum((prod(((X-con(u)).mul_ground(I/(v-u))for u in xs if u!=v),start=con(I)).mul_ground(h)
                    for v,h in zip(xs,hs)),con(Z))
    def dot(a,b):
        return sum((x*y for x,y in zip(a,b)),Z)
    alpha=n(Q(1,2))
    r,u=alpha,alpha/5
    za,va=(n(25)-E.unit)/35,(n(25)+E.unit)/35
    if orient<0:za,va=va,za
    z,v=alpha*za,alpha*va
    clocks=[Z,I,r,u,z,v,r]
    hr=r**3/(36*(r-I))
    gamma=hr/n(p.eval(1))
    h1,h2=gamma*ev(lift(p),za),gamma*ev(lift(p),va)
    hs=[Z,Z,hr,gamma*n(p.eval(Q(1,5))),h1,h2,hr*split_multiple]
    hz,hv=hs[4:6]
    assert hs[3]==-u**3*(2*r-u)/(36*(r-I)*(r-2*u))
    assert all(hs[2:]) and hs[6]!=hs[2] and len(set(clocks[:6]))==6
    g=[Z,n(Q(1,6)),Z,Z,Z,Z,Z]
    pw=lambda j:[a**j for a in clocks]
    def lin(M,b):
        A=[row[:]+[q]for row,q in zip(M,b)]
        assert len(A)==len(A[0])-1
        for k in range(len(A)):
            i=next(i for i in range(k,len(A))if A[i][k])
            A[k],A[i]=A[i],A[k]
            z=A[k][k]
            A[k]=[a/z for a in A[k]]
            for j in range(len(A)):
                if j!=k:
                    q=A[j][k]
                    A[j]=[a-q*b for a,b in zip(A[j],A[k])]
        return [a[-1]for a in A]
    def solve(nn,j,t,hs0=False):
        W=[pw(k)[:nn]for k in range(j)]
        if len(t)>j:W.append(g[:nn])
        if hs0:W.append(hs[:nn])
        return lin(W,t)
    ell=3*(r-I)*(r-2)
    A=[[Z],[I/2,I/2],
       solve(3,3,[r,r*r/2,r**3/3]),solve(4,4,[u,u*u/2,u**3/3,u**4/4+ell*hs[3]]),
       solve(5,4,[z,z*z/2,z**3/3,z**4/4+ell*hz,hz])]
    P4=fit(clocks[2:5],[(dot(A[j],pw(4))-clocks[j]**5/5)/hs[j]for j in range(2,5)])
    Q0=fit(clocks[2:5],[dot(A[j],hs)/hs[j]for j in range(2,5)])
    A.append(solve(6,5,[v,v*v/2,v**3/3,v**4/4+ell*hv,v**5/5+ev(P4,v)*hv,hv]))
    T5=fit(clocks[2:6],[(dot(A[j],pw(5))-clocks[j]**6/6)/hs[j]for j in range(2,6)])
    R0,S0=[fit(clocks[2:6],[dot(A[j],[x**k*h for x,h in zip(clocks,hs)])/hs[j]
                          for j in range(2,6)])for k in (1,2)]
    assert [f.degree()for f in (P4,Q0,T5,R0,S0)]==[2,2,2,2,3]
    coeff=lambda f,j:E.from_sympy(f.nth(j))
    T=lambda f:con(ell*coeff(f,3))+P4.mul_ground(coeff(f,4))+T5.mul_ground(coeff(f,5))
    te=lambda f:6*((ev(f,Z)+ev(f,I))/2-ev(f.integrate(),I))
    def tar(i):
        y,g0,h=clocks[i],g[i],hs[i]
        return [y**(j+1)/(j+1)+g0*te(X**j)+h*ev(T(X**j),y)for j in range(6)]+[
                g0/2+h,h*ev(Q0,y),h*ev(R0,y),h*ev(S0,y)]
    t7=tar(6)
    A.append(solve(6,5,t7[:5]+[t7[6]])+[Z])
    assert [len(a)for a in A]==list(range(1,8))
    assert not A[6][-1] and clocks[6]==clocks[2] and hs[6]!=hs[2]
    assert clocks[6]!=I and g[6]==g[2]==Z
    features=[pw(j)for j in range(6)]+[g]+[[y**k*h for y,h in zip(clocks,hs)]for k in range(3)]
    for j,a in enumerate(A):
        assert [dot(a,f)for f in features]==tar(j)
    print("Literal orientation %+d and split-height multiple %d: all 70 exact checks, live Q2, both true cubic drops, zero seventh self and unequal raw heights."%(orient,split_multiple))

if __name__=="__main__":
    shape()
    for i in (1,-1):
        physical(i,2)
    physical(1,3)
