#!/usr/bin/env python3
"""Exact delayed nonflat w repeat and its eight literal original rows."""
from math import prod
from sympy import Poly,QQ,Rational as Q,expand,sqrt,symbols
from types import SimpleNamespace

Y=symbols("Y")
x=Poly(Y,Y,domain=QQ)
rp=lambda f:Poly(f,Y,domain=QQ)
p=rp(Y*(2*Y-1)*(7*Y*Y-7*Y+1)/14)
J=p.integrate()
Efirst=rp(Y*Y-Q(15,28)*Y+Q(25,448))
Elast=rp(Y*Y-Q(95,63)*Y+Q(5,9))
V=(J*p.invert(Efirst)).rem(Efirst)
B0=Q(1,5)-V.nth(1)
M=(J-p*V).mul_ground(1/B0)
hw=J.eval(1)/V.eval(1)
e0=B0/V.eval(1)
p5=p+M.mul_ground(e0)
N=M*(x-1)

def shape():
    assert V==rp(Q(525,1768)-Q(107,221)*Y)
    assert B0==Q(756,1105)
    assert M==x*Efirst*Elast
    assert [f.discriminant()for f in (Efirst,Elast)]==[Q(25,392),Q(205,3969)]
    assert M.eval(1)==Q(233,9408) and hw==Q(-221,11585)
    assert e0==Q(-6048,1655) and p5.degree()==5 and p5.eval(1)==hw
    assert J.integrate().eval(1)==J.integrate().integrate().eval(1)==0
    s,t=Q(15,28),Q(25,448)
    assert s*s-28*s*t*t-9*s*t+63*t*t-3*t==0
    R=p.exquo(x).invert(M.exquo(x))
    W=((x*p).integrate().exquo(x)*R).rem(M.exquo(x))
    K=(-M.integrate().exquo(x)*R).rem(M.exquo(x))
    r2=(x*x*p).rem(M)
    U=(r2.integrate().exquo(x)*R).rem(M.exquo(x))
    assert (W.degree(),K.degree(),U.degree())==(2,2,3)
    assert (x*p).integrate().eval(1)==hw*W.eval(1)
    assert r2.integrate().eval(1)==hw*U.eval(1)
    assert M.integrate().eval(1)+hw*K.eval(1)==0
    for j in range(3):
        a=(x**j*p5).rem(N)
        assert a.integrate().eval(1)==0
    print("Exact separated nonquartic fifth is paid, and all three true shifted primitives vanish at its later unequal repeat.")

def physical(orient=1,split_multiple=2):
    E=QQ.algebraic_field(sqrt(2),sqrt(205))
    convert=E.from_sympy
    n=lambda a:convert(Q(a))
    Z,I=E.zero,E.one
    X=Poly(Y,Y,domain=E)
    con=lambda t:Poly.from_dict({(0,):t},Y,domain=E)
    def ev(f,t):
        a=Z
        for v in f.rep.to_list():a=a*t+v
        return a
    def fit(xs,hs):
        return sum((prod(((X-con(u)).mul_ground(I/(v-u))for u in xs if u!=v),start=con(I)).mul_ground(h)
                    for v,h in zip(xs,hs)),con(Z))
    def dot(a,b):
        return sum((x*y for x,y in zip(a,b)),Z)
    alpha=n(Q(5,6))
    R,U=(n(15)-5*convert(sqrt(2)))/56,(n(15)+5*convert(sqrt(2)))/56
    za,va=(n(95)-convert(sqrt(205)))/126,(n(95)+convert(sqrt(205)))/126
    if orient<0:za,va=va,za
    assert not ev(Efirst.set_domain(E),R) and not ev(Efirst.set_domain(E),U)
    assert not ev(Elast.set_domain(E),za) and not ev(Elast.set_domain(E),va)
    r,u,z,v=[alpha*j for j in (R,U,za,va)]
    w=alpha
    YS=[Z,I,r,u,z,v,w,w]
    hh1=[ev(p.set_domain(E),t)for t in (R,U,za,va)]
    hr=r**3/(36*(r-I))
    gamma=hr/hh1[0]
    hs=[Z,Z,*[gamma*t for t in hh1],gamma*n(hw),split_multiple*gamma*n(hw)]
    hz,hv=hs[4:6]
    assert hs[3]==-u**3*(2*r-u)/(36*(r-I)*(r-2*u))
    assert len(set(YS[:7]))==7 and YS[6]==YS[7]!=I
    assert all(hs[2:]) and hs[6]!=hs[7]
    g=[Z,n(Q(1,6)),Z,Z,Z,Z,Z,Z]
    pw=lambda k:[q**k for q in YS]
    def lin(M,b):
        A=[row[:]+[q]for row,q in zip(M,b)]
        assert len(A)==len(A[0])-1
        for k in range(len(A)):
            i=next(i for i in range(k,len(A))if A[i][k])
            A[k],A[i]=A[i],A[k]
            z=A[k][k]; A[k]=[a/z for a in A[k]]
            for j in range(len(A)):
                if j!=k:
                    q=A[j][k]; A[j]=[a-q*b for a,b in zip(A[j],A[k])]
        return [a[-1]for a in A]
    def solve(nn,j,t):
        W=[pw(k)[:nn]for k in range(j)]
        if len(t)>j:W.append(g[:nn])
        return lin(W,t)
    ell=3*(r-I)*(r-2)
    A=[[Z],[I/2,I/2],
       solve(3,3,[r,r*r/2,r**3/3]),solve(4,4,[u,u*u/2,u**3/3,u**4/4+ell*hs[3]]),
       solve(5,4,[z,z*z/2,z**3/3,z**4/4+ell*hz,hz])]
    P4=fit(YS[2:5],[(dot(A[j],pw(4))-YS[j]**5/5)/hs[j]for j in range(2,5)])
    Q0=fit(YS[2:5],[dot(A[j],hs)/hs[j]for j in range(2,5)])
    A.append(solve(6,5,[v,v*v/2,v**3/3,v**4/4+ell*hv,v**5/5+ev(P4,v)*hv,hv]))
    T5=fit(YS[2:6],[(dot(A[j],pw(5))-YS[j]**6/6)/hs[j]for j in range(2,6)])
    R0,S0=[fit(YS[2:6],[dot(A[j],[x**k*h for x,h in zip(YS,hs)])/hs[j]
                          for j in range(2,6)])for k in (1,2)]
    assert [f.degree()for f in (P4,Q0,T5,R0,S0)]==[2,2,2,2,3]
    coeff=lambda f,k:E.from_sympy(f.nth(k))
    T=lambda f:con(ell*coeff(f,3))+P4.mul_ground(coeff(f,4))+T5.mul_ground(coeff(f,5))
    te=lambda f:6*((ev(f,Z)+ev(f,I))/2-ev(f.integrate(),I))
    def tar(y,g0,h):
        return [y**(j+1)/(j+1)+g0*te(X**j)+h*ev(T(X**j),y)for j in range(6)]+[
                g0/2+h,h*ev(Q0,y),h*ev(R0,y),h*ev(S0,y)]
    tar_at=lambda j:tar(YS[j],g[j],hs[j])
    A.append(solve(7,6,tar_at(6)[:7]))
    A.append(solve(7,6,tar_at(7)[:7])+[Z])
    assert [len(line)for line in A]==list(range(1,9))
    assert not A[6][-1] and not A[7][-1]
    features=[pw(j)for j in range(6)]+[g]+[[q**k*h for q,h in zip(YS,hs)]for k in range(3)]
    for j,row in enumerate(A):
        assert [dot(row,f)for f in features]==tar_at(j)
    print("Literal orientation %+d, height multiple %d: all 80 original comparisons; live unequal split, zero seventh and eighth self."%(orient,split_multiple))
    return SimpleNamespace(YS=YS,hs=hs,g=g,A=A,tar=tar,lin=lin,dot=dot,n=n,E=E,
                           alpha=alpha,gamma=gamma,Z=Z,I=I)

if __name__=="__main__":
    shape()
    physical(1,2)
    physical(-1,2)
    physical(1,3)
