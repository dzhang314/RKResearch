"""Exact zero-self seventh compatibility with a moving quadratic scalar mark."""
import importlib.util
from pathlib import Path

HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location(
    "move",HERE.parent/"dirk14-boole-quadratic-alias-polynomial-cofactor/replay.py")
move=importlib.util.module_from_spec(spec)
spec.loader.exec_module(move)
five=move.five
B,P,X,Z,O=move.B,move.P,move.X,move.Z,move.O
fit,nz,row,dot,isolate=move.fit,move.nz,move.row,move.dot,move.isolate


def zero(poly):
    assert all(0 in z for z in poly.coeffs()),poly


def cut(poly,degree):
    q=P([poly[j]for j in range(degree+1)])
    zero(poly-q)
    return q


def divexact(poly,hull,degree):
    q,r=divmod(poly,hull)
    zero(r)
    return cut(q,degree)


def physical():
    *geom,_=five.pairing()
    y,B3,ell,F,p,pi,rt,fx,bw,om,T=geom
    q,h=five.certify(pi)
    E=B(".6")
    g,disc,pivot,head=move.sixth(q,h,E,p,move.gate(q,h))
    xs,hs,rows,ts,rr,alpha,beta=head
    M=P.from_roots(xs)
    H=[fit(xs,[x**j*v for x,v in zip(xs,hs)])for j in range(3)]
    C=[r-move.dotp(z,ts)for r,z in zip(rr,H)]
    e=nz(H[0][5]);phi=H[1][5]/e
    psi=cut(H[1]-phi*H[0],4)
    zero(psi-((X-phi)*H[0]-e*M))
    zero(H[2]-phi*H[1]-X*psi)
    kap=cut(C[1]-phi*C[0],2)
    pp=divexact(psi.integral()-kap*H[0],M,1)*(1/e)
    k=nz(cut(kap+(X-phi)*pp,0)[0])
    la=nz(1-pp[1])
    sigma=cut(C[2]-phi*C[1]-X*kap,3)
    delta0=-alpha*e
    delta=beta-alpha*(H[2][5]-phi*H[1][5])
    zero(la*sigma-pp*kap+k*C[0])
    assert 0 in la*delta+k*delta0
    zero(la*psi.integral().integral()-k*H[0].integral()+pp*psi.integral())

    G=divexact(psi.integral()*C[0]-kap*(H[0].integral()-delta0*p),M,2)
    x=isolate(G,[(".47295",".47298")],"1e-81")[0]
    val=nz(psi.integral()(x)/nz(kap(x)))
    for z in xs:
        nz(x-z)
    lit=row(xs,[x**(j+1)/(j+1)+val*ts[j](x)+(alpha*p(x) if j==5 else Z)
                for j in range(6)])+[Z]
    rows=[a+[Z]for a in rows]+[lit]
    xs,hs=[*xs,x],[*hs,val]
    for i,(r,x,h) in enumerate(zip(rows,xs,hs)):
        assert all(a.is_zero()for a in r[i+1:])
        for j in range(6):
            assert 0 in dot(r,[z**j for z in xs])-x**(j+1)/(j+1)-h*ts[j](x) \
                        -(alpha*p(x) if j==5 else Z)
        for j in range(3):
            assert 0 in dot(r,[z**j*t for z,t in zip(xs,hs)])-h*rr[j](x) \
                        -(beta*p(x) if j==2 else Z)
    assert rows[-1][-1].is_zero()
    print("E=.6 liveness: discriminant",disc.str(11),"weighted pivot",pivot.str(11))
    print("Exact simple seventh quadratic; clock, height and derivative:",
          xs[-1].str(16),hs[-1].str(16),G.derivative()(xs[-1]).str(13))
    print("Seven actual chronological rows, 63 scalar/marked identities, exact last self zero.")
    return geom,xs,hs,rows


def scalar_plane(geom,xs,hs):
    y,B3,ell,F,p,pi,rt,fx,bw,om,T=geom
    x,h=xs[-1],hs[-1]
    old,hh=xs[1:-1],hs[1:-1]
    hull=P.from_roots(old)
    bases=[X**(j+1)*T for j in range(3)]
    LL=[fit(old,[bb(z)/v for z,v in zip(old,hh)])for bb in bases]
    QQ=[fit(old,[z**j*p(z)/v for z,v in zip(old,hh)])for j in range(3)]
    aa=[h*ell0(x)-bb(x)for ell0,bb in zip(LL,bases)]
    rhs=h*hull(x)

    def realize(c0,c1):
        c2=(rhs-c0*aa[0]-c1*aa[1])/nz(aa[2])
        U=P([c0,c1,c2])
        cc=[c0,c1,c2]
        L=sum((a*u for a,u in zip(cc,LL)),-hull)
        Q0=sum((a*u for a,u in zip(cc,QQ)),P([]))
        eta=(pi(x)*L(x)/nz(T(x))-Q0(x))/nz(hull(x))
        Q=Q0+eta*hull
        K=Q*T-pi*L
        p4=divexact(K,P.from_roots(xs[1:]),4)
        return U,L,Q,K,p4,eta
    return realize


def attach(geom,xs,hs):
    y,B3,ell,F,p,pi,rt,fx,bw,om,T=geom
    U,L,Q,K,K4,eta=scalar_plane(geom,xs,hs)(B("1e-8"),B("-1e-8"))
    assert U[0]>0 and U[2]>0 and 4*U[0]*U[2]-U[1]*U[1]>0
    assert any(0 not in z for z in (Q%U).coeffs())
    splits=[("-1.267","-1.263"),(".164",".168"),(".656",".660"),(".883",".888")]
    ex=isolate(K4,splits,"1e-54")
    xnew=[*xs[1:],*ex]
    for i,x in enumerate(xnew):
        nz(U(x));nz(Q(x));nz(K.derivative()(x))
        for z in [*rt,*fx,*xnew[i+1:]]:
            nz(x-z)
    for x in [*fx,*rt]:
        nz(Q(x));nz(K(x))
    for x,h in zip(xs[1:],hs[1:]):
        assert 0 in K(x) and 0 in x*U(x)*T(x)/nz(L(x))-h
        assert 0 in p(x)*U(x)/nz(Q(x))-h
    wfix=[nz(g+Q(x)/nz(om.derivative()(x)*K(x)))for x,g in zip(fx,bw)]
    wnew=[nz(Q(x)/nz(om(x)*K.derivative()(x)))for x in xnew]
    assert all(0 in dot([*wfix,*wnew],[x**j for x in [*fx,*xnew]])-O/(j+1)
               for j in range(14))
    proper=(X-y)*K
    late=[Z,*xnew,y]; ws=[wfix[0],*wnew,wfix[-1]]
    w=[Z]+[Q(x)/nz(B3(x)*proper.derivative()(x))for x in late[1:]]
    g=[Z]+[U(x)/nz(B3(x)*proper.derivative()(x))for x in late[1:]]
    assert all(0 in a-b*p(x) for a,b,x in zip(w[:-1],ws[:-1],late[:-1]))
    assert all(0 in dot(w,[B3(x)*x**j for x in late])for j in range(5))
    assert all(0 in dot(g,[B3(x)*x**j for x in late])for j in range(8))
    Zs=[B3*z for z in five.null_row(ell)]
    zz=next(z for z in Zs if 0 not in z(y))
    out=[b*F(x)for x,b in zip(late[:-1],ws[:-1])]
    out.append(-dot(out,[zz(x)for x in late[:-1]])/nz(zz(y)))
    assert all(0 in dot(out,[z(x)for x in late])for z in Zs)
    print("Positive quadratic coefficient, live scalar attachment charge:",U[2].str(14),eta.str(14))
    print("Four unused simple real repaired roots:",[x.str(11)for x in ex])
    print("Ten distinct real repaired roots, 15 live scalar weights, scalar P13 and known paired old target.")
    return late,ws,g,w,out,K


def build():
    geom,xs,hs,rows=physical()
    return (geom,xs,hs,rows),attach(geom,xs,hs)


if __name__=="__main__":
    build()
