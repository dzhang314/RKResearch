#!/usr/bin/env python3
import sympy as S
Y=S.Symbol("Y")
Q=S.Rational

def primitive(p):
    z=S.integrate(p,Y)
    return S.expand(z-z.subs(Y,0))
def pfit(xs,ys):
    return S.expand(S.interpolate(list(zip(xs,ys)),Y))
def hull(xs):return S.prod(Y-x for x in xs).expand()
def row(xs,mom):
    C=S.Matrix([[x**k for x in xs]for k in range(len(xs))])
    return list(C.inv()*S.Matrix(mom))

def monogenic(m):
    xs=list(map(Q,(0,1,"2/3","3/4")))
    g=Y**m/6
    A=[[Q(0)],[Q(1,2),Q(1,2)]]
    P=[Q(0),Q(0),Q(1)]
    targets=lambda t,ps:[t**(j+1)/(j+1)+g.subs(Y,t)*p.subs(Y,t)for j,p in enumerate(ps)]
    def profile(j):
        vals=[]
        for i in range(1,len(A)):
            y=xs[i];u=sum(a*x**j for a,x in zip(A[i],xs[:i+1]))
            vals.append((u-y**(j+1)/(j+1))/g.subs(Y,y))
        return pfit(xs[1:len(A)],vals)
    A.append(row(xs[:3],targets(xs[2],P)))
    P.append(profile(3))
    A.append(row(xs[:4],targets(xs[3],P)))
    P.append(profile(4))
    X4=hull(xs);pc=sum(S.Poly(X4,Y).nth(j)*p for j,p in enumerate(P))
    H=Y/(m+1)+P[m]/6;R1=Y**2/(m+2)+P[m+1]/6
    ell=H-P[m]/6;assert ell==Y/(m+1)
    K0=S.expand(primitive(X4)+g*pc)
    fitland,r0=S.div(K0,X4,Y)
    assert not r0
    assert S.degree(fitland,Y)==1
    if m in (2,3):
        assert fitland.subs(Y,0)==0
        return
    v=-S.Poly(fitland,Y).nth(0)/S.Poly(fitland,Y).nth(1)
    assert v==sum(xs)/4 and v not in xs
    t=Q("5/4")
    assert t not in (*xs,v)
    A.append(row(xs,targets(v,P[:4]))+[Q(0)])
    d=fitland.subs(Y,t)
    A.append(row(xs,[z-d*t**j for j,z in enumerate(targets(t,P[:4]))])+[Q(0),d])
    yy=[*xs,v,t]
    h=[g.subs(Y,z)for z in yy]
    weights=list(map(Q,(1,"1/2","-3/4","2/3",0,-2)));eta=Q("2/7")
    # The fifth coefficient may be physically nonzero: its weighted input is zero.
    M=[[eta*weights[i]*a/weights[j] if weights[j] else Q("3/17") if i==5 else a
        for j,a in enumerate(z)]for i,z in enumerate(A)]
    assert d!=0 and A[4][4]==0 and A[5][4]==0 and M[5][4]!=0
    checks=0
    for i,y in enumerate(yy):
        vals=[*[Y**j for j in range(5)],g,Y*g]
        aim=targets(y,P)+[h[i]*H.subs(Y,y),h[i]*R1.subs(Y,y)]
        for p,q in zip(vals,aim):
            e=sum(a*p.subs(Y,x)for a,x in zip(A[i],yy[:i+1]))
            assert e==q
            u=sum(v*weights[j]*p.subs(Y,x)for j,(v,x)in enumerate(zip(M[i],yy[:i+1])))
            assert u==eta*weights[i]*q
            checks+=1
    assert checks==42
    r=pfit(yy,h)
    assert r==g and S.degree(r,Y)==m
    print(f"Monomial degree {m}: fifth clock {v}, separated sixth self {d}; 42 normalized and 42 weighted local reads.")

for m in (1,2,3):monogenic(m)
print("For degrees two and three, the reduced zero-self scalar quotient has only its root at the origin.")
print("These are local calibrated rows with a zero fifth weight, not signed scalar quadratures or ordinary-order tableaux.")
