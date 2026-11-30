"""Actual non-diagonal second and guarded moving third/fourth contacts."""
import importlib.util
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location(
    "four", HERE.parent/"dirk14-correlated-restore-constant-cofactor-four/replay.py"
)
src = importlib.util.module_from_spec(spec)
spec.loader.exec_module(src)
bas = src.bas
B,P,Mat,A = src.B,src.P,src.Mat,src.A
bas.ctx.dps=230
ZERO,ONE=B(0),B(1)
S0,S1,KAP,d,old,B3,delta,link = (
    src.S0,src.S1,src.KAP,src.d,src.old,src.B3,src.delta,src.link
)
REL=B("1/20")  # h_B=(1+REL)B^2/2, genuinely not diagonal.


def sqrt(v):
    assert v.v>0
    r=v.v.sqrt()
    return A(r,(c/(2*r) for c in v.d))


def data(nodes):
    x,y,z=[A(v,(ONE if i==j else ZERO for j in range(3)))for i,v in enumerate(nodes)]
    hx=x*x/2
    hy=(1+REL)*y*y/2
    tap=(hy-y*y/2)/(x-y)
    diag=y-tap
    t2a=4*x/3
    t2b=(tap*x*x+diag*y*y-y**3/3)/hy
    r0a=x
    r0b=(tap*hx+diag*hy)/hy
    t2s=(t2b-t2a)/(y-x)
    t2i=t2a-x*t2s
    r0s=(r0b-r0a)/(y-x)
    r0i=r0a-x*r0s
    h1s=(hy-hx)/(y-x)
    h1i=hx-x*h1s
    s=x+y
    p=x*y
    ell=z*z-s*z+p
    jl=z**3/3-s*z*z/2+p*z
    H1=h1s*z+h1i
    JH1=h1s*z*z/2+h1i*z
    q2=t2i+t2s*z-s
    q1=jl-q2*H1-ell*(r0i+r0s*z-h1s)
    q0=-jl*H1+ell*JH1
    disc=q1*q1-4*q2*q0
    hz=(-q1-sqrt(disc))/(2*q2)
    leading=(hz-H1)/ell
    linear=h1s-leading*s
    const=h1i+leading*p
    v0s=r0s-leading*t2s
    v0i=r0i-linear-leading*t2i
    B0=leading*(A("1/3")-v0s)
    H8=linear*linear-8*leading*const
    H6=linear*linear-6*leading*const
    H16=3*linear*linear-16*leading*const
    t=2*linear*const/H8
    JH=leading*t**3/3+linear*t*t/2+const*t
    ht=JH/(v0i+v0s*t)
    for q in (tap,B0,leading,const,H6,H16,hz,ht):
        bas.nz(q.v)

    g0=src.ev(S0,t)-KAP*link*src.ev(S0,A(d))*(t-d)*ht
    g1=src.ev(S1,t)-KAP*link*src.ev(S1,A(d))*(t-d)*ht
    w=-g0/g1
    co=link*(src.ev(S0,A(d))+w*src.ev(S1,A(d)))
    ts=[x,y,z,t]
    hs=[hx,hy,hz,ht]
    fs=[src.ev(S0,q)+w*src.ev(S1,q)-KAP*co*(q-d)*h for q,h in zip(ts,hs)]
    guards=[tap,q2,disc,B0,H8,H6,H16]
    return fs[:3],ts,hs,w,co,guards


def certify():
    z=list(map(B,(".02685",".13635",".3133")))
    jac=lambda vals:Mat([q.d for q in vals])
    for _ in range(14):
        f,*_=data(z)
        step=jac(f).solve(Mat([[v.v]for v in f]))
        z=[(v-dx).mid()for v,dx in zip(z,step)]
        if max(abs(v).upper()for v in step)<B("1e-153"):break
    ctr=[B(v.str(145,False))for v in z]
    rad=B("1e-111")
    box=[v+B(0,rad.upper())for v in ctr]
    f0,*_=data(ctr)
    fb,ts,hs,w,p,guards=data(box)
    J0=jac(f0).inv()
    Q=Mat([[J0[i,j].mid()for j in range(3)]for i in range(3)])
    bas.nz(Q.det())
    E=Mat([[int(i==j)for j in range(3)]for i in range(3)])-Q*jac(fb)
    norm=max(sum(abs(E[i,j]).upper()for j in range(3))for i in range(3))
    off=max(abs(z).upper()for z in Q*Mat([[v.v]for v in f0]))
    assert norm<B("0.5") and off<rad/2
    print("Strict joint scalar and causal root: radius 1e-111; offset",off.str(8),"derivative",norm.str(8))
    print("Non-diagonal second first tap",guards[0].v.str(16),
          "third leading/discriminant",guards[1].v.str(16),guards[2].v.str(16))
    print("Actual regular B0",guards[3].v.str(16),"moving w",w.v.str(16))
    return [q.v for q in ts],[q.v for q in hs],w.v,p.v


def read_rows(ts,hs):
    rows=[]
    coeff=[]
    mark=[]
    for i,(x,h) in enumerate(zip(ts,hs)):
        # T0,T1 required. T2 fixed after second, T3 after third.
        ts0=ts[:i+1]
        targets=[x**(j+1)/(j+1)+(ZERO if j==0 else h if j==1 else h*coeff[j-2](x))
                 for j in range(i+1)]
        row=list(Mat([[t**j for t in ts0]for j in range(i+1)]).solve(Mat([[v]for v in targets])))
        rows=[t+[ZERO]for t in rows]+[row]
        if i>=1:
            nn=len(ts0)
            interp=Mat([[t**j for j in range(nn)]for t in ts0])
            # Scalar j=i+1 and mark j=i-1 first determined.
            tv=[(bas.dot(r,[t**(i+1)for t in ts0])-t**(i+2)/(i+2))/y
                for r,t,y in zip(rows,ts0,hs)]
            rv=[bas.dot(r,[y*t**(i-1)for t,y in zip(ts0,hs)])/h
                for r,h in zip(rows,hs)]
            coeff.append(P(list(interp.solve(Mat([[v]for v in tv])))))
            mark.append(P(list(interp.solve(Mat([[v]for v in rv])))))
    assert all(rows[i][j].is_zero() for i in range(4)for j in range(i+1,4))
    assert 0 not in rows[1][0] and 0 in rows[3][3]
    I=Mat([[t**j for j in range(4)]for t in ts])
    finalt=[P([0]),P([1]),*coeff]
    t5=[(bas.dot(r,[t**5 for t in ts])-t**6/6)/h for r,t,h in zip(rows,ts,hs)]
    finalt.append(P(list(I.solve(Mat([[v]for v in t5])))))
    r3=[bas.dot(r,[u*t**3 for u,t in zip(hs,ts)])/h for r,h in zip(rows,hs)]
    finalr=[*mark,P(list(I.solve(Mat([[v]for v in r3]))))]
    for i,(r,x,h) in enumerate(zip(rows,ts,hs)):
        for j,p in enumerate(finalt):
            assert 0 in bas.dot(r,[t**j for t in ts])-x**(j+1)/(j+1)-h*p(x),(i,j)
        for j,p in enumerate(finalr):
            assert 0 in bas.dot(r,[u*t**j for t,u in zip(ts,hs)])-h*p(x),(i,j)
    print("Forty actual low reads; fourth self is exactly zero by the regular fourth law.")


def build():
    ts,hs,w,p=certify()
    S6=P(S0)+w*P(S1)
    brackets=[("-.110","-.065"),(".026",".028"),(".135",".138"),
              (".311",".315"),(".524",".529"),(".737",".742")]
    ss=bas.isolate(S6,brackets,"1e-88")
    Om=B3*S6
    g=[bas.nz(bas.integ(Om//P([-z,ONE]))/bas.nz(Om.derivative()(z)))for z in [*old,*ss]]
    T=P(list(Mat([[x**j for j in range(6)]for x in ss]).solve(
        Mat([[-p*p/bas.nz(v*Om.derivative()(x))]for x,v in zip(ss,g[3:])]))))
    o=[B("1e12"),B("2e12")]
    P2=P.from_roots(o)
    ys=[-T(x)/bas.nz(p*(x-d)*y*P2(x))for x,y in zip(ts,hs)]
    c=list(Mat([[x**j for j in range(4)]for x in ts]).solve(Mat([[v-x**4]for x,v in zip(ts,ys)])))
    P4=P(c+[ONE])
    xx=sorted([*ss,*bas.isolate(P4,brackets[:4],"1e-69"),*o])
    gap=min(bas.nz(y-x).lower() for x,y in zip(xx,xx[1:]))
    L=S6*P2*P4+KAP*T
    class Factored:
        def __call__(self,x):return S6(x)*(x-o[0])*(x-o[1])*P4(x)+KAP*T(x)
        def derivative(self):return L.derivative()
    late=bas.isolate(Factored(),[(x.mid()-gap/8,x.mid()+gap/8)for x in xx],"1e-55")
    for x in late:
        for y in [*ss,*old,d]:
            bas.nz(x-y)
    for x,y in zip(ts,hs):
        assert 0 in S6(x)-KAP*p*(x-d)*y and 0 in L(x)
        assert sum(0 in x-q for q in late)==1
    weights=[bas.nz(g[i]+KAP*p*p/bas.nz(Om.derivative()(x)*L(x)))for i,x in enumerate(old)]
    bw=[bas.nz(KAP*p*p/bas.nz(Om(x)*L.derivative()(x)))for x in late]
    rr=[Om(x)/p for x in late]
    G=[p/bas.nz(B3(x)*(x-d)*L.derivative()(x))for x in late]
    ga=[r-delta*B3(x)/bas.nz(B3(d))for x,r in zip(late,rr)]
    assert all(0 in bas.dot([*weights,*bw],[x**j for x in [*old,*late]])-ONE/(j+1)for j in range(14))
    assert all(0 in bas.dot(bw,[r*x**j for x,r in zip(late,rr)])for j in range(8))
    assert all(0 in bas.dot(bw,[r*r*x**j for x,r in zip(late,rr)])for j in range(2))
    assert all(0 in bas.dot(G,[v*x**j for x,v in zip(late,ga)])for j in range(6))
    print("Fifteen distinct live scalar weights and all prescribed signed moments; scaffold gap",gap.str(8))
    print("Separated fourth",ts[-1].str(17))
    read_rows(ts,hs)


if __name__=="__main__":
    build()
