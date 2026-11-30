"""An eighth literal row paid by a quadratic and three affine scalar equations."""
import importlib.util
from pathlib import Path

HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location(
    "seven",HERE.parent/"dirk14-boole-quadratic-alias-paired-seven/replay.py")
seven=importlib.util.module_from_spec(spec)
spec.loader.exec_module(seven)
move,five=seven.move,seven.five
B,P,X,Z,O=seven.B,seven.P,seven.X,seven.Z,seven.O
fit,nz,row,dot,isolate=seven.fit,seven.nz,seven.row,seven.dot,seven.isolate
cut,divexact,zero=seven.cut,seven.divexact,seven.zero
Mat=move.Mat


def physical(geom,xs,hs,rows,x):
    p=geom[4]
    q,h=xs[1:5],hs[1:5]
    E,z,v=xs[5],xs[-1],hs[-1]
    g,_,_,head=move.sixth(q,h,E,p,move.gate(q,h))
    nodes,hh,_,ts,rs,alpha,beta=head
    M=P.from_roots(nodes)
    H=[fit(nodes,[t**j*u for t,u in zip(nodes,hh)])for j in range(3)]
    e=nz(H[0][5]);phi=H[1][5]/e
    C=[r-move.dotp(Hj,ts)for r,Hj in zip(rs,H)]
    D=[-Hj.integral()+p*((beta if j==2 else Z)-alpha*Hj[5])
       for j,Hj in enumerate(H)]
    psi=cut(H[1]-phi*H[0],4)
    kap=cut(C[1]-phi*C[0],2)
    PP=divexact(psi.integral()-kap*H[0],M,1)*(1/e)
    k=nz(cut(kap+(X-phi)*PP,0)[0])
    la=nz(1-PP[1])
    Ez=v-H[0](z)
    xiz=nz((z-phi)*v-psi(z))
    assert 0 in k*Ez-PP(z)*xiz

    A=[P([dj(x),cj(x)])for cj,dj in zip(C,D)]
    Apsi=A[1]-phi*A[0]
    Tmark=(PP(x)*Apsi-k*A[0])*(1/nz(la*(z-x)*xiz))
    Ep=X-H[0](x)
    Xip=(x-phi)*X-psi(x)
    F=(A[0]-Ez*Tmark)*Xip-(Apsi-xiz*Tmark)*Ep
    a,b,c=nz(F[2]),F[1],F[0]
    disc=b*b-4*a*c
    assert disc>0
    hn=nz((-b+disc.sqrt())/(2*a))
    assert 0 in F(hn)
    tap=nz(Tmark(hn))
    d=nz((Apsi(hn)-tap*xiz)/nz(Xip(hn)))
    for z0 in xs:
        nz(x-z0)
    taps=row(nodes,[x**(j+1)/(j+1)+hn*ts[j](x)+(alpha*p(x)if j==5 else Z)
                    -tap*z**j-d*x**j for j in range(6)])+[tap,d]
    xs,hs=[*xs,x],[*hs,hn]
    rows=[r+[Z]for r in rows]+[taps]
    for i,(r,y,h) in enumerate(zip(rows,xs,hs)):
        assert all(a.is_zero()for a in r[i+1:])
        for j in range(6):
            assert 0 in dot(r,[z**j for z in xs])-y**(j+1)/(j+1)-h*ts[j](y) \
                        -(alpha*p(y)if j==5 else Z)
        for j in range(3):
            assert 0 in dot(r,[z**j*u for z,u in zip(xs,hs)])-h*rs[j](y) \
                        -(beta*p(y)if j==2 else Z)
    print("Literal eighth clock .34; height, discriminant:",
          hn.str(14),disc.str(14))
    print("Actual seventh-to-eighth tap and eighth self, both live:",
          tap.str(14),d.str(14))
    print("Eight actual chronological rows, 72 scalar/marked identities.")
    return xs,hs,rows


def attach(geom,xs,hs):
    y,B3,ell,F,p,pi,rt,fx,bw,om,T=geom
    x,hx,z,hz=xs[-1],hs[-1],xs[-2],hs[-2]
    q,h=xs[1:-2],hs[1:-2]
    M=P.from_roots(q)
    bases=[X**(j+1)*T for j in range(3)]
    Lb=[fit(q,[b(x)/h for x,h in zip(q,h)])for b in bases]
    Qb=[fit(q,[p(x)*x**j/h for x,h in zip(q,h)])for j in range(3)]
    et0=-pi(z)/nz(T(z))
    eb=[(pi(z)*a(z)/T(z)-b(z))/nz(M(z))for a,b in zip(Lb,Qb)]
    K0=M*(pi+et0*T)
    Kb=[(b+v*M)*T-pi*a for a,b,v in zip(Lb,Qb,eb)]
    mat=Mat([
        [hz*a(z)-b(z)for a,b in zip(Lb,bases)],
        [k(x)for k in Kb],
        [hx*a(x)-b(x)for a,b in zip(Lb,bases)],
    ])
    determinant=nz(mat.det())
    coeff=list(mat.solve(Mat([[hz*M(z)],[-K0(x)],[hx*M(x)]])))
    U=P(coeff)
    assert U[2]<0 and U[1]*U[1]-4*U[0]*U[2]<0
    L=sum((a*b for a,b in zip(coeff,Lb)),-M)
    Q=sum((a*b for a,b in zip(coeff,Qb)),P([]))+(et0+dot(coeff,eb))*M
    assert any(0 not in a for a in (Q%U).coeffs())
    K=Q*T-pi*L
    cc=divexact(K,P.from_roots(xs[1:]),3)
    ex=isolate(cc,[(".144",".146"),(".446",".448"),("1.010","1.013")],"1e-52")
    xx=[*xs[1:],*ex]
    for i,v in enumerate(xx):
        nz(U(v));nz(Q(v));nz(K.derivative()(v))
        for w in [*fx,*rt,*xx[i+1:]]:
            nz(v-w)
    for v in [*fx,*rt]:
        nz(K(v));nz(Q(v))
    for v,h in zip(xs[1:],hs[1:]):
        assert 0 in K(v) and 0 in v*U(v)*T(v)/nz(L(v))-h
        assert 0 in p(v)*U(v)/nz(Q(v))-h
    w0=[nz(g+Q(x)/nz(om.derivative()(x)*K(x)))for x,g in zip(fx,bw)]
    w1=[nz(Q(x)/nz(om(x)*K.derivative()(x)))for x in xx]
    assert all(0 in dot([*w0,*w1],[x**j for x in [*fx,*xx]])-O/(j+1)
               for j in range(14))
    late,ws=[Z,*xx,y],[w0[0],*w1,w0[-1]]
    proper=(X-y)*K
    W=[Z]+[Q(x)/nz(B3(x)*proper.derivative()(x))for x in late[1:]]
    G=[Z]+[U(x)/nz(B3(x)*proper.derivative()(x))for x in late[1:]]
    assert all(0 in w-b*p(x)for w,b,x in zip(W[:-1],ws[:-1],late[:-1]))
    assert all(0 in dot(W,[B3(x)*x**j for x in late])for j in range(5))
    assert all(0 in dot(G,[B3(x)*x**j for x in late])for j in range(8))
    Zs=[B3*z for z in five.null_row(ell)]
    zo=next(z for z in Zs if 0 not in z(y))
    out=[b*F(x)for x,b in zip(late[:-1],ws[:-1])]
    out.append(-dot(out,[zo(x)for x in late[:-1]])/nz(zo(y)))
    assert all(0 in dot(out,[z(x)for x in late])for z in Zs)
    print("Three affine scalar pivots, determinant",determinant.str(12))
    print("Negative-definite quadratic mark; unused real roots:",[x.str(12)for x in ex])
    print("Fifteen live scalar weights, ten real repaired roots, P13 and known paired old target.")
    return late,ws,G,W,out,K


def build():
    geom,xs,hs,rows=seven.physical()
    xs,hs,rows=physical(geom,xs,hs,rows,B(".34"))
    return (geom,xs,hs,rows), attach(geom,xs,hs)


if __name__=="__main__":
    build()
