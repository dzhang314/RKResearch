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
def head(v,q,r=Q(2,3),u=Q(3,4),e=Q(1,7)):
    t=5*v/3
    yy=[Z,Q(1),r,u,q,Z,t]
    assert v and e and len(set(yy[:5]+[t,v]))==7
    lam=1-Y/v
    R=Y*(Y-v)/(6*(1-v))
    assert all(val(lam,x) for x in yy)
    Ps=[Z,Z,Q(1)]
    A=[[Z],[Q(1,2),Q(1,2)]]
    def baseout(t,ps):
        return [t**(j+1)/(j+1)+val(R,t)*val(p,t) for j,p in enumerate(ps)]
    def sample(j,inds):
        return [(literal(yy,A,i,Y**j)-yy[i]**(j+1)/(j+1))/val(R,yy[i])for i in inds]
    A.append(power_row(yy[:3],baseout(r,Ps)))
    Ps.append(pfit(yy[1:3],sample(3,range(1,3))))
    A.append(power_row(yy[:4],baseout(u,Ps)))
    Ps.append(pfit(yy[1:4],sample(4,range(1,4))))
    A.append(power_row(yy[:5],baseout(q,Ps)))
    A.append(power_row(yy[:5],[e*val(p,Z)for p in Ps])+[Z])
    Pn=[poly(lam*p)for p in Ps]
    G=[*[val(R,x)for x in yy[:5]],e]
    P5=pfit(yy[1:6],[(literal(yy,A,i,Y**5)-yy[i]**6/6)*val(lam,yy[i])/G[i] for i in range(1,6)])
    Pn.append(P5)
    F=hull(yy[:5])
    FP=S.Poly(F,Y)
    Fp=sum(FP.nth(j)*p for j,p in enumerate(Pn))
    d=t/8
    g=S.cancel(val(lam,t)*(d*val(F,t)-val(prim(F),t))/val(Fp,t))
    G.append(g)
    delta=g-val(R,t)
    assert g and delta
    Dtap=-t*delta/(24*e)
    QQ=[]
    for j in range(3):
        f=S.Poly(R*Y**j,Y)
        Qj=poly(sum(f.nth(k)*p for k,p in enumerate(Pn[:5]))+S.cancel(lam*prim(f.as_expr())/R))
        assert S.degree(Qj,Y)<=4 and (d*t**j==val(prim(f.as_expr()),t)/val(R,t)-e*Dtap*(Q(1) if j==0 else Z)/delta)
        QQ.append(Qj)
    row=power_row(yy[:5],[t**(j+1)/(j+1)+g*val(p,t)/val(lam,t)-d*t**j for j,p in enumerate(Pn[:5])])
    row[0]-=Dtap
    A.append(row+[Dtap,d])
    P6=pfit(yy[1:],[(literal(yy,A,i,Y**6)-yy[i]**7/7)*val(lam,yy[i])/G[i]for i in range(1,7)])
    Pn.append(P6)
    assert S.degree(P5,Y)<=4 and S.degree(P6,Y)<=5 and A[6][5]*A[6][6]!=0
    for i,y in enumerate(yy):
        for j,P in enumerate(Pn):
            assert literal(yy,A,i,Y**j)==y**(j+1)/(j+1)+G[i]*val(P,y)/val(lam,y)
        for j,mark in enumerate(QQ):
            assert dot(A[i],[G[k]*yy[k]**j for k in range(i+1)])==G[i]*val(mark,y)/val(lam,y)
    return yy,A,G,lam,Pn,QQ

def scalar(v,eta,b,head0):
    ys,A,g,lam,Pn,marks=head0
    proper=[eta*y for y in [*ys[1:5],ys[6]]]
    known=[Z,Q(1),b,*proper]
    assert len(set(known))==len(known)
    core=hull(known,X)
    polys=[S.div(core,X-x,X)for x in proper]
    assert all(not r for _,r in polys)
    V=[[integ(pi*X**j)for j in range(6)]for pi,r in polys]
    L=[[x*z for z in row]for x,row in zip(proper[:4],V[:4])]
    gamma=1/(6*(1-v))
    p0=L[0]
    rows=[*[[a-c for a,c in zip(row,p0)]for row in L[1:]],
          [g[6]*a+gamma*v*val(lam,ys[6])/eta*c for a,c in zip(V[4],p0)],
          [integ(core*X**j)for j in range(6)]]
    C=S.Matrix([row[:5]for row in rows])
    assert C.det()!=0
    w0=list(C.inv()*S.Matrix([-row[5]for row in rows]))+[Q(1)]
    R5=sum(c*X**j for j,c in enumerate(w0))
    Om=poly(R5*core,X)
    I=[dot(row,w0)for row in V]
    K=-gamma*v*proper[0]*I[0]/eta
    assert K!=0 and all(a!=0 for a in I)
    assert all(g[i]*a==K*val(lam,ys[i])for i,a in zip([1,2,3,4,6],I))
    assert integ(Om)==0
    Omj=S.Poly(Om,X)
    Ip=sum(Omj.nth(k)*X**j/(k-j)for k in range(1,14)for j in range(k))
    assert S.gcd(R5,core*(X-eta*v),X)==1
    assert S.gcd(R5,S.diff(R5,X)*Ip,X)==1
    return Om,poly(Ip,X),poly(R5,X),K

def cert():
    from flint import arb, arb_poly, ctx
    ctx.dps=135
    def a(p):
        n,d=S.fraction(p)
        return arb(int(n))/int(d)
    def ev(p,x):
        pp=S.Poly(p,X)
        return arb_poly([a(c)for c in reversed(pp.all_coeffs())])(x)
    def zero(t):assert t.contains(0)
    v,eta,b=Q(1,3),Q(9,25),Q(8,25)
    ys,A,g,lam,Pn,marks=H0=head(v,Q(6,5))
    Om,Ip,R5,K=scalar(v,eta,b,H0)
    roots=S.polys.polytools.intervals(R5,eps=Q(1,10**85))
    assert len(roots)==5 and all(m==1 and lo<hi for (lo,hi),m in roots)
    tail=[a(lo).union(a(hi))for (lo,hi),m in roots]
    xh=[eta*y for y in ys]
    xx=[a(x)for x in [*xh[:5],xh[6],Q(1),b]]+tail
    assert len(xx)==13
    assert all(0<x<1 for j,x in enumerate(xx)if j not in (0,6))
    for j,x in enumerate(xx):
        for z in xx[:j]: assert abs(x-z)>arb(".029")
        assert abs(1-x/a(eta*v))>arb(".013")
    dX=S.diff(Om,X)
    W=[ev(Ip,x)/ev(dX,x)for x in xx]
    HH=[a(K)/ev(dX,x) if j not in (6,7) else arb(0) for j,x in enumerate(xx)]
    w6=HH[0]/a(g[5])
    w1=W[0]-w6
    assert all(abs(w)>arb(".001") for w in [w1,w6,*W[1:]])
    assert all(H!=0 for j,H in enumerate(HH)if j not in (6,7))
    for k in range(14):
        zero(dot(W,[x**k for x in xx])-arb(1)/(k+1))
    for k in range(10):
        zero(dot(HH,[(x-1)*(x-a(b))*x**k for x in xx]))
    defect=-integ(X*Om)
    assert defect
    zero(dot(W,[x**14 for x in xx])-arb(1)/15-a(defect))
    print("Scalar rule: 13 numerical sites, both origin weights and all proper weights live; gaps > .029.")
    print("Exact degree-13 signed scalar rule and ten B2-mark cardinal moments.")
    print("Scalar order-15 defect sign:", S.sign(defect))
    wh=[]
    for i in [0,1,2,3,4,5,6]:
        x=xh[i]
        ww=val(Ip,x,X)/val(dX,x,X)
        if i==0:ww-=K/(g[5]*val(dX,x,X))
        if i==5:ww=K/(g[5]*val(dX,x,X))
        wh.append(ww)
    assert all(abs(w)>Q(1,1000)for w in wh)
    H=[(w*z)/val(lam,y)for (w,z,y) in zip(wh,g,ys)]
    assert H[0]==0 and H[5]==K/val(dX,Z,X) and all(H[i]==K/val(dX,xh[i],X)for i in range(1,7))
    M=[[eta*wh[i]*c/wh[j]for j,c in enumerate(row)]for i,row in enumerate(A)]
    assert M[5][5]==0 and M[6][5] and M[6][6]
    assert ys[0]==ys[5]==0 and A[0]==[0] and any(z!=0 for z in M[5])
    n=0
    for i,(y,hh) in enumerate(zip(ys,H)):
        for j,p in enumerate(Pn):
            assert dot(M[i],[w*yj**j for w,yj in zip(wh,ys)])==eta*(wh[i]*y**(j+1)/(j+1)+hh*val(p,y))
            n+=1
        for j,p in enumerate(marks):
            assert dot(M[i],[w*gj*yj**j for w,gj,yj in zip(wh,g,ys)])==eta*hh*val(p,y)
            n+=1
    assert n==70
    assert g[6]==Q(348095,11212506) and A[6][5]==-Q(35525,1210950648) and A[6][6]==Q(5,72)
    print("Literal seventh: separated 5/9, nonmonomial height 348095/11212506, repeat tap -35525/1210950648, self 5/72.")
    print("Both origin copies have distinct physical rows; all 70 independently signed raw reads pass.")
    print("No old orientation, eighth row, forward restoration, or DIRK14 upper bound.")
if __name__=="__main__":
    cert()
