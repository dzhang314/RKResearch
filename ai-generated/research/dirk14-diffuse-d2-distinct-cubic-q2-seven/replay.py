#!/usr/bin/env python3
import sympy as S
Y,X=S.symbols("Y X")
Q=S.Rational
Z=Q(0)
def poly(p,x=Y):return S.Poly(p,x).as_expr()
def prim(p,x=Y):
    P=S.Poly(p,x)
    return sum(c*x**(k[0]+1)/(k[0]+1) for k,c in P.terms())
def pfit(xs,ys,x=Y):
    return poly(S.interpolate(list(zip(xs,ys)),x),x)
def hull(xs,x=Y):return poly(S.prod(x-a for a in xs),x)
def val(p,t,x=Y):return p.subs(x,t)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def integ(p,x=X):return prim(p,x).subs(x,1)
def power_row(xs,m):return list(S.Matrix([[x**j for x in xs]for j in range(len(xs))]).inv()*S.Matrix(m))
def literal(ys,A,i,p):
    return dot(A[i],[p.subs(Y,t)for t in ys[:i+1]])

def cubic_head(t,y,r=Q(2,3),u=Q(3,4),q=Q(6,5)):
    ys=[Z,Q(1),r,u,q,t,y]
    assert len(set(ys))==7 and t!=0
    l=1-5*Y/t+5*Y**2/t**2
    gam=Q(1,6)/(1-t+t*t/5)
    R=gam*Y*(Y**2-t*Y+t*t/5)
    assert poly(R-gam*t*t/5*Y*l)==0
    assert all(l.subs(Y,x) for x in ys)
    A=[[Z],[Q(1,2),Q(1,2)]]
    ps=[Z,Z,Q(1)]
    gg=[val(R,x)for x in ys[:5]]
    def targ(y,g,ps):
        return [y**(j+1)/(j+1)+g*val(p,y)for j,p in enumerate(ps)]
    def bias(j,i):
        return (literal(ys,A,i,Y**j)-ys[i]**(j+1)/(j+1))/gg[i]
    for j in (3,4):
        A.append(power_row(ys[:j],targ(ys[j-1],gg[j-1],ps)))
        ps.append(pfit(ys[1:j],[bias(j,i)for i in range(1,j)]))
    A.append(power_row(ys[:5],targ(q,gg[4],ps)))
    ps.append(pfit(ys[1:5],[bias(5,i)for i in range(1,5)]))
    def P(f):
        return sum(c*p for c,p in zip([S.Poly(f,Y).nth(j)for j in range(6)],ps))
    F=hull(ys[:5])
    ts=t/12
    gt=(ts*val(F,t)-val(prim(F),t))/val(P(F),t)
    Dt=gt-val(R,t)
    assert all(x for x in (gt,Dt))
    gg.append(gt)
    A.append(power_row(ys[:5],[w-ts*t**j for j,w in enumerate(targ(t,gt,ps[:5]))])+[ts])
    roots=[S.cancel(prim(R*Y**j)/R)for j in range(3)]
    assert all(val(f,t)==ts*t**j for j,f in enumerate(roots))
    assert poly(prim(R*Y**2)-(t+Y)*prim(R*Y)+t*Y*prim(R)-gam*Y**3*(t-Y)**3/30)==0
    f0,f1,f2=[val(f,y)for f in roots]
    dm=(f1-y*f0)/((t-y)*Dt)
    d=(t*f0-f1)/(t-y)
    K=dm*val(F,t)-val(P(F),y)
    assert K!=0
    gy=(val(prim(F),y)-d*val(F,y)+dm*val(R,y)*val(F,t))/K
    Dy=gy-val(R,y)
    assert all(x for x in (gy,Dy,dm,d))
    a=dm*Dy
    gg.append(gy)
    A.append(power_row(ys[:5],[w-a*t**j-d*y**j for j,w in enumerate(targ(y,gy,ps[:5]))])+[a,d])
    ms=[poly(S.cancel(l*(P(R*Y**j)+f)))for j,f in enumerate(roots)]
    psn=[poly(l*p)for p in ps]
    psn.append(pfit(ys[1:],[val(l,ys[i])*bias(6,i)for i in range(1,7)]))
    assert all(S.degree(p,Y)<=5 for p in psn if p)
    H=hull(ys[1:6])
    mo=dot(A[6],[g*z**2 for g,z in zip(gg,ys)])
    k=(mo*val(l,y)/gy-val(ms[2],y))/val(H,y)
    assert k!=0
    ms[2]=poly(ms[2]+k*H)
    assert all(S.degree(f,Y)<=5 for f in ms)
    for i,x in enumerate(ys):
        for j,f in enumerate(psn):
            assert literal(ys,A,i,Y**j)==x**(j+1)/(j+1)+gg[i]*val(f,x)/val(l,x)
        for j,f in enumerate(ms):
            O=dot(A[i],[g*z**j for g,z in zip(gg,ys)])
            assert O==gg[i]*val(f,x)/val(l,x)
    return ys,A,gg,l,psn,ms,k

def certify():
    from flint import arb,arb_poly,ctx
    ctx.dps=150
    def a(x):
        n,d=S.fraction(x)
        return arb(int(n))/int(d)
    def ev(f,x):
        return arb_poly([a(c)for c in reversed(S.Poly(f,X).all_coeffs())])(x)
    def zero(v):
        assert v.contains(0)
    t,y,eta,tau=Q(2,5),Q(4,5),Q(69,100),-Q(1,10**12)
    ys,A,g,lam,P,marks,k=cubic_head(t,y)
    print("Normalized first and second proper departures at 2/5 and 4/5; the released degree-five mark is nonzero.")
    print("Exact nonzero correction coefficient:",k)
    xs=[eta*y for y in ys[1:]]
    L=hull(xs,X)
    J=[S.Poly(S.jacobi(j,1,1,2*X-1),X).monic().as_expr()for j in range(7)]
    mu=lambda p:integ(X*(1-X)*p)
    assert all(mu(f*X**j)==0 for i,f in enumerate(J)for j in range(i))
    mu2=[mu(p**2)for p in J]
    assert all(u>0 for u in mu2)
    dL=S.diff(L,X)
    c=[x*val(lam,y)/(G*val(dL,x,X))for x,y,G in zip(xs,ys[1:],g[1:])]
    D=sum(f*dot(c,[val(f,x,X)for x in xs])/u for f,u in zip(J[:6],mu2))
    V=poly(J[6]+tau*D,X)
    Om=poly(X*(X-1)*L*V,X)
    Ip=poly(sum(S.Poly(Om,X).nth(j)*X**i/(j-i)for j in range(1,15)for i in range(j)),X)
    for x,y,G in zip(xs,ys[1:],g[1:]):
        assert val(Ip,x,X)*G==-tau*x*val(lam,y)
    assert S.gcd(V,X*(X-1)*L*lam.subs(Y,X/eta),X)==1
    Do=S.diff(Om,X)
    roots=S.polys.polytools.intervals(V,eps=Q(1,10**90))
    assert len(roots)==6 and all(m==1 and l<h for (l,h),m in roots)
    fillers=[a(l).union(a(h))for (l,h),m in roots]
    xx=[a(z)for z in [Z,Q(1),*xs]]+fillers
    assert all(0<x<1 for x in xx[2:])
    for i,x in enumerate(xx):
        assert abs(ev(lam.subs(Y,X/eta),x))>arb(".025")
        for z in xx[:i]:assert abs(x-z)>arb(".031")
    wi=[ev(Ip,x)/ev(Do,x)for x in xx]
    assert all(abs(w)>arb(".00027")for w in wi)
    oldb=12
    b=xx[oldb]
    hh=[arb(0)if i in (0,1,oldb)else -a(tau)*x/ev(Do,x)for i,x in enumerate(xx)]
    for j in range(14):
        zero(dot(wi,[x**j for x in xx])-arb(1)/(j+1))
    for j in range(10):
        zero(dot(hh,[(x-1)*(x-b)*x**j for x in xx]))
    f=-integ(Om)
    assert f!=0
    zero(dot(wi,[x**14 for x in xx])-arb(1)/15-a(f))
    print("14 distinct sites in [0,1], gaps > .031; all physical scalar masses > .00027 in magnitude.")
    print("All 14 scalar and 10 marked cardinal moments; strict scalar order-15 defect sign:",S.sign(f))
    ww=[val(Ip,x,X)/val(Do,x,X)for x in [Z,*xs]]
    H=[w*G/val(lam,y)for w,G,y in zip(ww,g,ys)]
    assert H[0]==0 and all(H[i]==-tau*xs[i-1]/val(Do,xs[i-1],X)for i in range(1,7))
    nn=0
    for i,(x,p) in enumerate(zip(ys,H)):
        ar=[eta*ww[i]*r/ww[j]for j,r in enumerate(A[i])]
        for k,f in enumerate(P):
            assert dot(ar,[w*z**k for w,z in zip(ww,ys)])==eta*(ww[i]*x**(k+1)/(k+1)+p*val(f,x))
            nn+=1
        for k,f in enumerate(marks):
            assert dot(ar,[w*G*z**k for w,G,z in zip(ww,g,ys)])==eta*p*val(f,x)
            nn+=1
    assert nn==70
    print("All 70 physical signed raw comparisons survive the scalar attachment with no repeated clock.")
    print("No old orientation, eighth, forward restoration, or ordinary order-fourteen claim.")
if __name__=="__main__":
    certify()
