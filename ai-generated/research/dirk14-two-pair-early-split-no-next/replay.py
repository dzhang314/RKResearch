#!/usr/bin/env python3
"""Exact earliest split normal form and the true polar next-row failure."""
from sympy import (Matrix,Poly,QQ,Rational as Q,cancel,discriminant,expand,
                   factor,groebner,rem,resultant,symbols,symmetrize)
Y,s,t,h,e=symbols("Y s t h e")
def rp(f):return Poly(f,Y,domain=QQ)
X=rp(Y)
def classification():
    d=(5*t-3*s+2)/10
    E=Y**3-s*Y**2+t*Y-d
    M=Y*(Y-1)*E
    P=Y**3*(Y-1)**2*(Y+h)/30
    p=P.diff(Y,2)
    q=cancel(p/Y)
    Js=[P.diff(Y),Y*P.diff(Y)-P,Poly(M,Y).integrate().as_expr()]
    assert p.subs(Y,1)==(h+1)/15 and Js[2].subs(Y,1).expand()==0
    def vec(x):return [rem(x,E,Y).expand().coeff(Y,j)for j in range(3)]
    A,B=vec(q),vec(Y*q)
    dets=[Matrix([A,B,vec(cancel(a/(Y*(Y-1))))]).det()for a in Js]
    f=[Poly(expand(z),s,t,h,domain=QQ).primitive()[1].as_expr()for z in dets]
    G=groebner(f,s,t,h,domain=QQ)
    PIV=4*h+5*t-2
    assert G.reduce(h*h*(h+1)*(7*h+4)*PIV**3)[1]==0
    g0,g1,*_=map(lambda p:p.as_expr(),G.polys)
    assert expand(g0.subs(t,(2-4*h)/5)-(2*h+3*s-4)**2/9)==0
    assert expand(E.subs({s:(4-2*h)/3,t:(2-4*h)/5},simultaneous=True)-q)==0
    assert expand(g1.subs(h,0)-(5*t-2)**2*(3*s-5*t-2)/75)==0
    assert expand(E.subs({h:0,s:(5*t+2)/3},simultaneous=True).subs(Y,0))==0
    assert expand(g1.subs(h,Q(-4,7))-3*(7*t-6)**2*(7*s-7*t-6)/2401)==0
    p=p.subs(h,Q(-4,7))
    E=E.subs(s,t+Q(6,7))
    assert expand(E.subs({t:1,Y:1}))==0
    r,u,l,m=symbols("r u l m")
    eq=(2*u-r)*r**3*p.subs(Y,u)-u**3*(2*r-u)*p.subs(Y,r)
    eq=cancel(eq/(r*u*(u-r)))
    assert expand(eq.subs(r,1)-Q(2,35)*(5*u-1)*(7*u*u-7*u+2))==0
    assert discriminant(7*u*u-7*u+2,u)==-7
    assert expand(E.subs(Y,Q(1,5))+(35*t-27)/875)==0
    s1,s2,bind=symmetrize(eq,[r,u],formal=True)
    assert not s2
    eq2=s1.subs({bind[0][0]:l,bind[1][0]:m})
    eq2=eq2.subs({l:t+Q(6,7)-Y,m:t-Y*(t+Q(6,7)-Y)},simultaneous=True)
    assert expand(resultant(E,eq2,Y)+8*(t-1)**2*(7*t-6)**3/52521875)==0
    E0=rp(E.subs(t,Q(27,35)))
    assert E0==rp((5*Y-1)*(35*Y*Y-50*Y+17)/175)
    print("Three exact remainder determinants and full pivot split force the unique separated earliest split shape, with first-proper pair {1,1/5}.")
    return rp(p),X*(X-1)*E0

def next_test(p,M):
    q=p.exquo(X).invert(M.exquo(X))
    V,W,K=[(u.integrate().exquo(X)*q).rem(M.exquo(X))for u in (p,X*p,-M)]
    C=(M.integrate()+p*K).exquo(M)
    B0=(p.integrate()-p*V).exquo(M)
    B1=((X*p).integrate()-p*W).exquo(M)
    q2,r2=(X*X*p).div(M)
    U=(r2.integrate().exquo(X)*q).rem(M.exquo(X))
    B2=(r2.integrate()-p*U).exquo(M)
    v,w,k,c,b0,b1,b2,u,z=[q.as_expr()for q in (V,W,K,C,B0,B1,B2,U,q2)]
    assert k==(Y-1)*(Y-Q(221,225)) or expand(k-(Y-1)*(Y-Q(221,225)))==0
    assert all(q.eval(1)==0 for q in (V,W,K,U))
    tau=c+e*k
    f1=tau*(Y-1)*e+(v-w)*e+b1-b0
    f2=tau*((Y*Y-1)*e+z)+(v-u)*e+b2-b0
    assert expand(resultant(f1,f2,e)+Y*Y*(Y-1)**6*(225*Y-221)/135000)==0
    y=Q(221,225)
    assert M.eval(y)!=0 and k.subs(Y,y)==0
    F1,F2=f1.subs(Y,y),f2.subs(Y,y)
    assert expand(F1+(382*e-12375)/151875)==0
    assert expand(F2+(396232*e-12841425)/68343750)==0
    assert F2.subs(e,Q(12375,382))==Q(169,2148750)
    print("The true next-row determinant has a sole separated degree-drop factor; the two original affine specializations are incompatible.")

if __name__=="__main__":
    next_test(*classification())
