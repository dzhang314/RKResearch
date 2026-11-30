"""Constant-cofactor scalar attachment and three genuine reverse rows."""
from flint import arb as B, arb_poly as P, arb_mat as Mat, ctx
import sympy as S

ctx.dps = 195
ZERO, ONE = B(0), B(1)
KAP = B("1e-42")
x = S.Symbol("X")
X = P([0, 1])


def nz(v):
    assert 0 not in v, v
    return v


def sign(v):
    return 1 if v > 0 else -1 if v < 0 else 0


def dot(u, v):
    return sum((a*b for a,b in zip(u,v)), ZERO)


def integ(p):
    return p.integral()(ONE)


def interval(a,b):
    return (a+b)/2+B(0,((b-a)/2).upper())


def isolate(p, brackets, width="1e-96"):
    out = []
    for low, high in brackets:
        lo,hi = B(low).mid(),B(high).mid()
        sl,sh = sign(p(lo)),sign(p(hi))
        assert sl*sh==-1,(lo,hi,p(lo),p(hi))
        while hi-lo>B(width):
            mid=((lo+hi)/2).mid()
            m=sign(p(mid))
            assert m
            if m==sl:
                lo=mid
            else:
                hi=mid
        u=interval(lo,hi)
        nz(p.derivative()(u))
        out.append(u)
    return out


BASE_BRACKETS = [
    (".026", ".028"), (".135", ".138"), (".311", ".315"),
    (".524", ".529"), (".737", ".742"), (".969", ".972"),
]


def scalar_reference():
    a=S.Rational(89,1000)
    v,u=1-a,1+S.Rational(5,3)*a
    w=S.Rational(".97")
    weight=S.Poly((x-1)*(x-u),x)
    def m(k):
        return sum(weight.nth(j)/S.Rational(k+j+1) for j in range(3))
    rs=[]
    for degree in (5,6):
        G=S.Matrix([[m(i+j) for j in range(degree)]for i in range(degree)])
        rr=list(G.inv()*S.Matrix([-m(i+degree)for i in range(degree)]))+[S.Integer(1)]
        rs.append(S.Poly(sum(v*x**j for j,v in enumerate(rr)),x))
    R5,R6=rs
    assert R5(v)!=0 and R6(v)!=0
    qq=(R6*S.Poly(x-w,x)-((v-w)*R6(v)/R5(v))*R5).exquo(S.Poly(x-v,x))
    S6=P([B(str(qq.nth(j))) for j in range(7)])
    roots=isolate(S6,BASE_BRACKETS,"1e-122")
    old=[ONE,B(str(u)),B(str(v))]
    d=B(str(1+a))
    B3=P.from_roots(old)
    ref=B3*S6
    g=[nz(integ(ref//P([-z,ONE]))/nz(ref.derivative()(z))) for z in [*old,*roots]]
    assert all(0 in dot(g,[z**k for z in [*old,*roots]])-ONE/(k+1) for k in range(14))
    delta=B(str(S.Rational(71,264)*a**6))
    # r(d) must equal delta, and m is proportional to the constant p.
    p=nz(B3(d)*S6(d)/delta)
    T=P(list(Mat([[z**k for k in range(6)]for z in roots]).solve(Mat(
        [[-p**2/nz(gg*ref.derivative()(z))]for z,gg in zip(roots,g[3:])]))))
    print("All nine actual reference weights are guarded; minimum absolute value",
          min(abs(z).lower() for z in g).str(12))
    return old,d,B3,S6,roots,g,delta,p,T


def build():
    old,d,B3,S6,roots,g,delta,p,T=scalar_reference()
    F2=S6-(KAP*p/2)*X**2*(X-d)
    A,B1=isolate(F2,BASE_BRACKETS[:2],"1e-135")
    ab=A+B1
    pr=A*B1
    F3=2*(4*X-3*ab)*S6-KAP*p*(X-d)*X*(ab*X-4*pr)
    C=isolate(F3,BASE_BRACKETS[2:3],"1e-125")[0]
    h=[nz(A**2/2),nz(B1**2/2),nz(C*(ab*C-4*pr)/(2*nz(4*C-3*ab)))]
    nz(h[2]-C**2/2)
    selected=[A,B1,C]
    anchor=[B("1e7"),B("2e7"),B("3e7")]
    P3=P.from_roots(anchor)
    targets=[-T(t)/nz(p*(t-d)*hh*P3(t)) for t,hh in zip(selected,h)]
    qq=Mat([[t**j for j in range(3)]for t in selected]).solve(
        Mat([[v-t**3]for t,v in zip(selected,targets)]))
    Q3=P(list(qq)+[ONE])
    P6=P3*Q3
    p6r=isolate(Q3,BASE_BRACKETS[:3],"1e-97")+anchor
    ref=sorted([*roots,*p6r])
    gap=min(nz(v-u).lower() for u,v in zip(ref,ref[1:]))
    assert gap>0
    rad=gap/8
    brackets=[(t.mid()-rad,t.mid()+rad) for t in ref]
    L=S6*P6+KAP*T
    late=isolate(L,brackets,"1e-76")
    for t in late:
        for u in [*old,d,*roots]:
            nz(t-u)
    for j,t in enumerate(selected):
        only=[v for v in late if 0 in t-v]
        assert len(only)==1
        assert 0 in L(t)
    print("Twelve outward real simple late roots; min reference-root gap",gap.str(12))

    Om=B3*S6
    ww=[nz(g[j]+KAP*p**2/nz(Om.derivative()(z)*L(z))) for j,z in enumerate(old)]
    latew=[nz(KAP*p**2/nz(Om(z)*L.derivative()(z))) for z in late]
    rr=[Om(z)/p for z in late]
    B4=B3*(X-d)
    G=[p/nz(B4(z)*L.derivative()(z)) for z in late]
    gam=[r-delta*B3(z)/nz(B3(d)) for z,r in zip(late,rr)]
    assert all(0 in dot([*ww,*latew],[t**k for t in [*old,*late]])-ONE/(k+1) for k in range(14))
    assert all(0 in dot(latew,[r*z**k for r,z in zip(rr,late)]) for k in range(8))
    assert all(0 in dot(latew,[r*r*z**k for r,z in zip(rr,late)]) for k in range(2))
    assert all(0 in dot(G,[r*z**k for r,z in zip(gam,late)]) for k in range(6))

    for t,hh in zip(selected,h):
        assert 0 in S6(t)/(KAP*p*(t-d))-hh
    vand=Mat([[t**j for t in selected]for j in range(3)])
    tap3=list(vand.solve(Mat([[C],[C*C/2+h[2]],[C**3/3+4*C*h[2]/3]])))
    assert 0 in tap3[2]-C/3
    assert 0 in dot(tap3,h)-C*h[2]
    taps=[[A,ZERO,ZERO],[ZERO,B1,ZERO],tap3]
    def evaluate(v):
        return [dot(row,v) for row in taps]
    for j in range(6):
        vals=evaluate([t**j for t in selected])
        if j==0:
            want=selected
        elif j==1:
            want=[t**2/2+v for t,v in zip(selected,h)]
        elif j==2:
            want=[t**3/3+4*t*v/3 for t,v in zip(selected,h)]
        else:
            # Three actual values define the ratio on P2, allowed since j>=3.
            coeff=Mat([[t**k for k in range(3)] for t in selected]).solve(
                Mat([[(v-t**(j+1)/(j+1))/z]for v,t,z in zip(vals,selected,h)]))
            want=[t**(j+1)/(j+1)+z*dot(list(coeff),[1,t,t*t]) for t,z in zip(selected,h)]
        assert all(0 in v-w for v,w in zip(vals,want))
    for j in range(4):
        vals=evaluate([z*t**j for z,t in zip(h,selected)])
        if j==0:
            want=[t*z for t,z in zip(selected,h)]
        else:
            coeff=Mat([[t**k for k in range(3)] for t in selected]).solve(
                Mat([[v/z]for v,z in zip(vals,h)]))
            want=[z*dot(list(coeff),[1,t,t*t]) for t,z in zip(selected,h)]
        assert all(0 in v-w for v,w in zip(vals,want))
    print("Exact scalar, signed grade-seven and correlated marker moments; all weights live.")
    print("Three true causal reverse rows, all thirty scalar/marked tests; third is non-diagonal.")
    print("Third height minus diagonal:",(h[2]-C*C/2).str(17))


if __name__=="__main__":
    build()
