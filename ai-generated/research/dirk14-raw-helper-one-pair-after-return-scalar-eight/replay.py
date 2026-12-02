#!/usr/bin/env python3
"""All original scalar, direct and shifted physical rows on the exact scalar branch."""
from flint import arb_mat
from scalar import actual, O, I, X, at, fit, hull, near, q, sn

def dot(a,b):
    assert len(a)==len(b)
    return sum((x*y for x,y in zip(a,b)),O)
def ls(A,b):
    M=arb_mat(A);sn(M.det())
    xx=M.solve(arb_mat([[x]for x in b]))
    return [xx[i,0]for i in range(len(b))]
def pw(x,n):return [[y**j for y in x]for j in range(n+1)]
E0=lambda f:6*((f(0)+f(1))/2-f.integral()(1))

def main(report=True):
    B=actual(report)
    eta,r,u,v,z,w=map(B.get,["e","r","u","v","z","w"])
    phi,kap,xi=B["phi"],B["kap"],B["xi"]
    hy=B["hy"]
    hr,hu,ht,hv,hz=hy(r),hy(u),2*hy(I),hy(v),hy(z)
    for a in [hr,hu,ht,hv,hz]:sn(a)
    lr=3*(r-1)*(r-2)
    lu=6*(1-r)*(1-u)-u**3*(2*r-u)/(12*hu)
    sn(lr-lu)
    Ln=fit([r,u],[lr*phi(r),lu*phi(u)])
    ell=lambda y:Ln(y)/phi(y)
    M4=hull([O,I,r,u]);M5=hull([O,I,r,u,v]);F6=hull([O,I,r,u,v,z])
    xs=[r,u,I,v,z]
    P=fit(xs[:3],[-(y-w)*M4.integral()(y)/(kap*y)for y in xs[:3]])-Ln*M4[3]
    C=fit(xs[:4],[-(y-w)*M5.integral()(y)/(kap*y)for y in xs[:4]])-P*M5[4]-Ln*M5[3]
    Tn=lambda f:Ln*at(f,3)+P*at(f,4)+C*at(f,5)
    T=lambda f,y:Tn(f)(y)/phi(y)
    tar=lambda f,y,g,h:f.integral()(y)+g*E0(f)+h*T(f,y)
    ys=[O,I,r,u,I,v,z]
    gs=[O,I/6,O,O,-I/6,O,O]
    hh=[O,O,hr,hu,ht,hv,hz]
    rows=[[O],[I/2,I/2],ls(pw(ys[:3],2),[r,r*r/2,r**3/3])]
    rows.append(ls(pw(ys[:4],2)+[gs[:4]],[u,u*u/2,u**3/3,hu]))
    for i,p0 in [(4,3),(5,4),(6,5)]:
        rows.append(ls(pw(ys[:i+1],p0)+[gs[:i+1]],
             [*[tar(X**j,ys[i],gs[i],hh[i])for j in range(p0+1)],hh[i]+gs[i]/2]))
    d=ls(pw(ys,5)+[gs],[*[T(X**j,w)for j in range(6)],I])
    idx=[2,3,4,5,6]
    Qh=fit(xs,[phi(ys[i])*dot(rows[i],hh[:i+1])/hh[i]for i in idx])
    near(at(Qh,3));near(at(Qh,4))
    Qh=type(X)([at(Qh,j)for j in range(3)])
    sw=Qh(w)/phi(w)-dot(d,hh)
    sn(sw)
    R=fit([O,*xs],[O,*[y/(y-w)for y in xs]])
    V=(X-w)*R-X+F6*(w/F6(w))
    for a in V.coeffs():near(a)
    hlead=fit(xs,[(y-w)*R.integral()(y)/y for y in xs])+Tn(R)*kap
    near(at(hlead,3));near(at(hlead,4))
    rw=B["wgt"]
    b=[rw[0],rw[1]/2,rw[2],rw[3],rw[1]/2,rw[4],rw[5],O]
    for b0 in b[:7]:sn(b0)
    G=[p*g for p,g in zip(b,[*gs,O])]
    H=[*[p*h for p,h in zip(b[:7],hh)],xi]
    Ys=[*ys,w]
    J3=[h*ell(y)for h,y in zip(H,Ys)]
    raw=[[O]*8 for _ in range(8)]
    for i,Aa in enumerate(rows):
        for j,a in enumerate(Aa):raw[i][j]=eta*b[i]*a/b[j]
    for j,a in enumerate(d):raw[7][j]=eta*xi*a/b[j]
    raw[7][7]=eta*sw
    assert all(raw[i][j]==0 for i in range(8)for j in range(i+1,8))
    near(H[1]+H[4]-B["Hc"](eta));near(G[1]+G[4])
    for i in [2,3,5,6]:near(H[i]-B["Hc"](eta*Ys[i]))
    act=lambda a:[dot(v,a)/eta for v in raw]
    for a,h,g in zip(act(G),H,G):near(a-h-g/2)
    for j in range(6):
        vv=act([b0*y**j for b0,y in zip(b,Ys)])
        aim=[b0*(X**j).integral()(y)+g*E0(X**j)+h*T(X**j,y)
             for b0,y,g,h in zip(b,Ys,G,H)]
        for a,k in zip(vv,aim):near(a-k)
    for a,b0,y,g,j3 in zip(act([b0*y**3 for b0,y in zip(b,Ys)]),b,Ys,G,J3):
        near(a-b0*y**4/4-3*g/2-j3)
    for q0 in [H,J3]:
        for p0,vi in [(2,q0),(3,[(y-w)*h for y,h in zip(Ys,q0)])]:
            a=act(vi)
            n=fit(xs,[a[i]*phi(Ys[i])/H[i]for i in idx])
            for j in range(p0+1,5):near(at(n,j))
            for ai,h,y in zip(a,H,Ys):near(ai-h*n(y)/phi(y))
    if report:
        print("The actual moved signed eight replays all 48 original scalar and 32 direct/shifted H,D3 outputs.")
        print("Both physical trap weights, both independent numerator directions and the genuine zero helper self are live.")
        print("No ninth, forward restores or full ordinary order is claimed.")
    return locals()

if __name__=="__main__":
    main()
