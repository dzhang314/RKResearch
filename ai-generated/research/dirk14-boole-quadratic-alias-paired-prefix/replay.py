"""A real paired scalar attachment and physical origin plus three proper rows."""
import importlib.util
from pathlib import Path
from flint import arb as B, arb_mat as Mat, arb_poly as P, ctx

HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location(
    "ori",HERE.parent/"dirk14-boole-quadratic-alias-orientation/replay.py")
ori=importlib.util.module_from_spec(spec)
spec.loader.exec_module(ori)
S=ori.S
ctx.dps=180
ZERO,ONE=B(0),B(1)
X=P([0,1])
GAP=1/B(10)**20


def nz(t):
    assert 0 not in t,t
    return t


def sig(t):
    return 1 if t>0 else -1 if t<0 else 0


def val(t):
    z=ori.K.to_sympy(ori.K.convert(t))
    a=z.xreplace({ori.sqrt:S.Integer(0)})
    b=(z-a)/ori.sqrt
    assert a.is_Rational and b.is_Rational
    return B(str(a))+B(str(b))*B(305).sqrt()


def dot(a,b):
    return sum((x*y for x,y in zip(a,b)),ZERO)


def it(p,k=0):
    return sum((p[j]/(j+k+1)for j in range(len(p))),ZERO)


def isolate(p,boxes,width):
    out=[]
    for ll,hh in boxes:
        l,h=B(ll).mid(),B(hh).mid()
        sl,sh=sig(p(l)),sig(p(h))
        assert sl*sh==-1,(l,h,p(l),p(h))
        while h-l>B(width):
            t=((l+h)/2).mid()
            ss=sig(p(t))
            assert ss,(l,h)
            if ss==sl:l=t
            else:h=t
        rt=(l+h)/2+B(0,((h-l)/2).upper())
        nz(p.derivative()(rt))
        out.append(rt)
    return out


def null_row(a):
    k=next(i for i,t in enumerate(a) if 0 not in t)
    rs=[]
    for i in range(len(a)):
        if i==k:continue
        v=[ZERO]*len(a)
        v[i]=ONE;v[k]=-a[i]/a[k]
        rs.append(P(v))
    return rs


def paired_geometry():
    f,nodes,e,_=ori.orient(ori.old_data())
    old=[val(t)for t in nodes]
    ell=[val(v)for v in e]
    orient=P([val(f.nth(j))for j in range(7)])
    last=isolate(orient,[(".483",".486")],"1e-110")[0]
    for t in [ZERO,*old]:nz(last-t)
    B3=P.from_roots(old)
    Phi=B3*(X-last)
    U2=null_row([ell[j+1]-last*ell[j]for j in range(3)])
    tests=[(Phi*X**j).derivative() for j in range(4)]+[Phi*t for t in U2]
    trial=Mat([[it(f,i+2)for i in range(5)]for f in tests[:5]])
    pivot=nz(trial.det())
    h=P(list(trial.solve(Mat([[-it(f,7)]for f in tests[:5]])))+[ONE])
    assert all(0 in it(X**2*h*f)for f in tests)
    F=X**2*h*(ONE/7)
    p=F.derivative()
    pi=p//X
    assert pi.degree()==5
    rr=isolate(pi,[(".066",".068"),(".213",".216"),(".516",".519"),
                   (".785",".788"),(".932",".935")],"1e-85")
    fixed=[ZERO,*old,last]
    for a in fixed:
        for b in rr:nz(a-b)
    Or=Phi*p
    refs=[*fixed,*rr]
    gg=[nz(it(Or//(X-x))/nz(Or.derivative()(x)))for x in refs]
    assert all(0 in dot(gg,[z**j for z in refs])-ONE/(j+1)for j in range(14))
    print("Real omitted clock",last.str(16),"five live paired root brackets; signed reference weights guarded.")
    print("Paired primitive moment solve determinant:",pivot.str(13))
    P5=P.from_roots(list(map(B,("-.1",".13",".35",".62","1.15"))))
    T=P(list(Mat([[z**i for i in range(5)]for z in rr]).solve(
      Mat([[-ONE/nz(w*Or.derivative()(z))]for z,w in zip(rr,gg[5:])]))))
    L=pi*P5+GAP*T
    scaffold=sorted([*rr,*map(B,("-.1",".13",".35",".62","1.15"))])
    sep=min(nz(b-a).lower()for a,b in zip(scaffold,scaffold[1:]))
    rows=isolate(L,[(z.mid()-sep/8,z.mid()+sep/8)for z in scaffold],"1e-63")
    for z in rows:
        for u in refs:nz(z-u)
    # Reorder only the live chronological prefix after the true origin.
    labels=[next(i for i,z in enumerate(rows)if z>B(a) and z<B(b))
            for a,b in ((".066",".068"),(".213",".216"),(".516",".519"))]
    proper=[rows[i]for i in [*labels,*(i for i in range(10) if i not in labels)]]
    bfix=[nz(w+GAP/nz(Or.derivative()(z)*L(z)))for z,w in zip(fixed,gg)]
    bnew=[nz(GAP/nz(Or(z)*L.derivative()(z)))for z in proper]
    sites=[*fixed,*proper]
    bw=[*bfix,*bnew]
    assert all(0 in dot(bw,[z**j for z in sites])-ONE/(j+1)for j in range(14))
    proper_hull=(X-last)*L
    late=[ZERO,*proper,last]
    w=[bfix[0],*bnew,bfix[-1]]
    W=[ZERO]+[GAP/nz(B3(z)*proper_hull.derivative()(z))for z in late[1:]]
    assert all(0 in W[j]-p(late[j])*w[j]for j in range(11))
    for j in range(5):
        assert 0 in dot(W,[B3(z)*z**j for z in late])
    # A full-coordinate target extending the actual retained paired output,
    # only on the known old shallow band (not the entire actual Z7).
    Z0=[B3*t for t in null_row(ell)]
    Z=next(t for t in Z0 if 0 not in t(last))
    V=[a*F(t)for a,t in zip(w[:-1],late[:-1])]
    V.append(-dot(V,[Z(z)for z in late[:-1]])/nz(Z(last)))
    assert all(0 in dot(V,[Z(z)for z in late])for Z in Z0)
    print("All fifteen literal scalar weights live, paired input and omitted-target old band paid.")
    return late,w,B3,proper_hull,p


def physical():
    x,w,B3,H,p=paired_geometry()
    a,b,c=x[1:4]
    h1=a**3/6
    h2=(B(4)/5)*b**3/6
    rows=[[ZERO]*4,[a/2,a/2,ZERO,ZERO]]
    r2=list(Mat([[ONE,ONE,ONE],[ZERO,a,b],[ZERO,a*a,b*b]]).solve(
        Mat([[b],[b*b/2],[b**3/3+h2]])))
    rows.append(r2+[ZERO])
    T3a=3*a/2
    T3b=(r2[1]*a**3+r2[2]*b**3-b**4/4)/h2
    R0a=a/2
    R0b=(r2[1]*h1+r2[2]*h2)/h2
    T3=P([T3a-a*(T3b-T3a)/(b-a),(T3b-T3a)/(b-a)])
    R0=P([R0a-a*(R0b-R0a)/(b-a),(R0b-R0a)/(b-a)])
    pp=Mat([[a,a*a],[b,b*b]]).solve(Mat([[h1],[h2]]))
    HH=P([ZERO,*list(pp)])
    hull=P.from_roots([ZERO,a,b])
    A=T3(c)-a-b
    E=hull.integral()(c)
    D=E-A*HH(c)-hull(c)*(R0(c)-HH[2])
    F=-E*HH(c)+hull(c)*HH.integral()(c)
    NZ=nz(A);dis=D*D-4*A*F
    assert dis>0
    h3=nz((-D-dis.sqrt())/(2*NZ))
    hs=[h1,h2,h3]
    r3=list(Mat([[u**j for u in x[:4]]for j in range(4)]).solve(
      Mat([[c],[c*c/2],[c**3/3+h3],[c**4/4+h3*T3(c)]])))
    rows.append(r3)
    u=P(list(Mat([[v**j for j in range(3)]for v in x[1:4]]).solve(
        Mat([[GAP*h/nz(p(v))]for v,h in zip(x[1:4],hs)]))))
    nz(u[2])
    for z in x[1:]:nz(u(z))
    markers=[ZERO]+[u(z)/nz(B3(z)*H.derivative()(z))for z in x[1:]]
    assert all(0 in h-markers[i]/w[i]for i,h in enumerate(hs,1))
    assert all(0 in dot(markers,[B3(z)*z**j for z in x])for j in range(8))
    VV=Mat([[v**j for j in range(3)]for v in x[1:4]])
    tt=[P([]),P([]),P([ONE]),T3]
    rr=[R0]
    phys=[ZERO,*hs]
    for j in (4,5):
        vals=[(dot(row,[v**j for v in x[:4]])-v**(j+1)/(j+1))/h
              for row,v,h in zip(rows[1:],x[1:4],hs)]
        tt.append(P(list(VV.solve(Mat([[v]for v in vals])))))
    for j in (1,2,3):
        vals=[dot(row,[h*v**j for h,v in zip(phys,x[:4])])/h
              for row,h in zip(rows[1:],hs)]
        rr.append(P(list(VV.solve(Mat([[v]for v in vals])))))
    for i,(r,v,h)in enumerate(zip(rows,x[:4],phys)):
        assert all(r[j].is_zero()for j in range(i+1,4))
        for j,T in enumerate(tt):
            assert 0 in dot(r,[t**j for t in x[:4]])-v**(j+1)/(j+1)-h*T(v),(i,j)
        for j,R in enumerate(rr):
            assert 0 in dot(r,[fv*t**j for fv,t in zip(phys,x[:4])])-h*R(v),(i,j)
    print("Five independent proposed origin-zero marks by constant plus quadratic cubic-pad basis.")
    print("Literal origin plus three proper rows; true third-proper discriminant",dis.str(15))
    print("Forty actual scalar/marked reads; remaining reverse rows and actual high dual closure unproved.")


if __name__=="__main__":
    physical()
