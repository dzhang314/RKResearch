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

def monogenic(m=1):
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
    t=-4*v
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

    return yy,h,A,P,H,R1,weights,eta

Y0,h0,A0,P0,H0,S0,w0,eta=monogenic()
live=[i for i,b in enumerate(w0)if b];assert len(live)==5
Hg=Q("1/7")
T=[Y0[j]for j in live]
a=row(T,[Hg*p.subs(Y,0)for p in P0])
ar=[a[live.index(j)]if j in live else Q(0)for j in range(6)]+[Q(0)]
A=[*A0,ar];t=[*Y0,Q(0)];g=[*h0,Hg];w=[*w0,Q("-1/3")]
assert sum(w[i]for i,t0 in enumerate(t)if not t0)==Q("2/3")
def aY(i,j):
    return sum(c*tt**j for c,tt in zip(A[i],t[:i+1]))
def ratio(i,j):
    return (aY(i,j)-t[i]**(j+1)/(j+1))/g[i]
P5=pfit(t[1:6],[ratio(i,5)for i in range(1,6)])
L=hull(t[1:6]);lc=S.Poly(P5,Y).nth(4)
assert lc and L.subs(Y,0)
s=S.cancel((P5.subs(Y,0)-ratio(6,5))/(lc*L.subs(Y,0)))
b=1+s*Y
assert s==Q("-48/29")
assert [i for i,t0 in enumerate(t)if b.subs(Y,t0)==0]==[4]
P5n=S.expand(b*P5-s*lc*L)
assert S.degree(P5n,Y)<=4
# A degree-five numerator for the next scalar bias is uniquely calibrated at
# the five proper old positions and the now genuinely marked repeated origin.
P6n=pfit(t[1:],[b.subs(Y,t[i])*ratio(i,6)for i in range(1,7)])
assert S.degree(P6n,Y)<=5
P=[*[S.expand(b*p)for p in P0],P5n,P6n]
marks=[S.expand(b*p)for p in (H0,S0,Y**3/4+P0[3]/6)]
assert all(S.degree(p,Y)<=4 for p in P[:6]+marks if p!=0)
M=[[eta*w[i]*c/w[j] if w[j] else (Q("3/17") if i==5 else Q("9/19") if i==6 else c)
    for j,c in enumerate(r)]for i,r in enumerate(A)]
assert M[6][-1]==0 and M[6][4]==Q("9/19") and w[4]==0 and w[6]*g[6]!=0 and t[0]==t[6]==0

h=[(w[i]*g[i]/b.subs(Y,u) if i!=4 else Q("2/11"))for i,u in enumerate(t)]
assert all(b.subs(Y,u)*r==ww*gg for u,r,ww,gg in zip(t,h,w,g))
assert h[0]==0 and h[4]!=0 and h[6]!=0
assert all(p.subs(Y,t[4])==0 for p in P+marks)
count=0
for i,(tt,gg) in enumerate(zip(t,g)):
    for j,p in enumerate(P):
        R=w[i]*tt**(j+1)/(j+1)+h[i]*p.subs(Y,tt)
        if i!=4:assert w[i]*aY(i,j)==R
        assert sum(v*w[l]*t[l]**j for l,v in enumerate(M[i]))==eta*R
        count+=1
    for j,p in enumerate(marks):
        R=h[i]*p.subs(Y,tt)
        if i!=4:assert sum(v*w[i]*g[l]*t[l]**j for l,v in enumerate(A[i]))==R
        assert sum(v*w[l]*g[l]*t[l]**j for l,v in enumerate(M[i]))==eta*R
        count+=1
assert count==70
for i in (5,6):
    # Removing precisely the nonzero raw tap to the dead fifth changes the actual
    # h action but none of the observed scalar or three low marked actions.
    assert M[i][4]*h[4]!=0
    left=sum(h0*t0 for h0,t0 in zip(h,M[i]))
    right=sum(h0*t0 for j,(h0,t0) in enumerate(zip(h,M[i])) if j!=4)
    assert left-right==M[i][4]*h[4]
    assert w[4]*t[4]**6==0 and w[4]*g[4]==0
print("The affine cofactor is -48/29 and vanishes exactly at the zero-weight fifth.")
print("Seven literal chronological rows pay all seventy actual weighted scalar/marked comparisons with an independent raw fifth h.")
print("The next two rows have genuine nonzero taps to that raw h; the later origin has its own live marked height and zero self.")
print("Local raw profile only, not a signed scalar quadrature, full forward restoration, or DIRK14 order.")
