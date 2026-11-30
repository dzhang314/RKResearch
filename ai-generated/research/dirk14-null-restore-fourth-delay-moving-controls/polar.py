"""Certify the deceptive paired-gate root, and reject it by the true cofactor."""
from circuit import B,D,X,circuit,guard,mat,moment,nz,var,prod
from scale_guard import literal
from chart import dp,rat

decimal_center=(
    ".460499029419087628427947808594627265791395115914362883474875174214883077",
    ".187741188994496118982483036110183912394779586609545672688598600233256758",
    ".917077655587553243580643662361948173281579592007493641972046852095836905",
    "-1.43315428216664066237137937564496161694444171417213990088555816529701504",
    "2.43117194362539746519231244674050923973824952259932275187655350993374614",
    ".386444333488401392627349075237499977491664954494057633765860756024415592",
    ".761599311402912429046551199484569744142948308682255944185250904605343711",
    ".942938725870392245009595234019112326314693462113332205389126612630760998",
)


def evaluate(p):
    F=circuit(*(var(x,i)for i,x in enumerate(p)))
    r=[*F.low,F.c,F.pstar(F.tx)]
    return F,mat([[g.v]for g in r]),mat([g.ds for g in r])


def box():
    rad=B("1e-48")
    m=[B(t).mid()for t in decimal_center]
    assert all(x.is_exact() for x in m)
    _,U,Q=evaluate(m)
    R=mat([[v.mid()for v in row]for row in Q.inv().tolist()])
    nz(R.det())
    xx=[q+B(0,rad.upper()) for q in m]
    F,V,K=evaluate(xx)
    I=mat([[int(i==j)for i in range(8)]for j in range(8)])
    E=I-R*K
    assert all(sum(abs(q).upper() for q in row)<B("1e-8") for row in E.tolist())
    assert all(abs(q)<rad/3 for q in R*U)
    assert all(0 in q for q in V)
    return [D(t)for t in xx],F,E


def check():
    x,F,E=box()
    r,u,v,eps,a,s,eta,w=x
    # Regular committed lower readings and physical scalar ingress at the
    # branch on which the misleading two residuals are exactly zero.
    H=F.H
    A=literal(H)
    y=w/eta;h=F.h
    selftap=(h*(H.Q+H.kap-H.T(H.p0))(y)-H.p0.J()(y))/(h-H.p0(y))
    guard(selftap)
    rhs=A.cmds(y,D(0),h)[:7]
    from circuit import solve,cofactor_quotient
    tap=solve([[p**j for p in A.Y]for j in range(6)]+[A.G],
              [q-selftap*t for q,t in zip(rhs,[y**j for j in range(6)]+[D(0)])])+[selftap]
    Y,G,H1=A.Y+[y],A.G+[D(0)],A.H+[h]
    features=[[t**j for t in Y]for j in range(6)]+[G,H1,[k*q for k,q in zip(Y,H1)]]
    assert all(0 in (dp(tap,c)-q).v for c,q in zip(features,A.cmds(y,D(0),h)))
    Q=F.L2
    assert Q[2].v.is_exact() and Q[2].v==1
    dis=(Q[1]*Q[1]-4*Q[0]).sqroot()
    fill=[(-Q[1]-dis)/2,(-Q[1]+dis)/2]
    xs=[D(0),D(1),1-s,1-a*s,*[eta*t for t in F.H.nodes],w,F.tx,*fill]
    assert len(xs)==13
    for j,x0 in enumerate(xs):
        for q in xs[:j]:
            assert abs((x0-q).v)>B(".055")
    W=X*F.Phi
    Om=W*F.Eq*(X-w)*(X-F.tx)*Q
    assert 0 in moment(Om).v
    bs=[moment(cofactor_quotient(Om,t,13))/
        prod(t-q for i,q in enumerate(xs) if i!=j) for j,t in enumerate(xs)]
    assert all(abs(z.v)>B(".000001") for z in bs)
    for k in range(14):
        assert 0 in (dp(bs,[t**k for t in xs])-rat(1,k+1)).v
    trueh=F.tx*eta**3*F.alpha/moment(W*F.Eq*(X-w)*Q)
    assert abs(trueh.v-F.h0.v)>B(".08")
    nz(F.ampl.v)
    assert 0 in F.ah.v and 0 in F.rs(F.t).v
    print("strict outward contraction for the actual lower plus clock and scalar-pair pole equations")
    print("all 13 scalar sites separated by .055, live masses, actual 72 low reads")
    print("regular forced vs cofactor ninth height:",F.h0.v.str(14),trueh.v.str(14))
    print("strict nonzero true cofactor residual:",F.ampl.v.str(14))
    return x,F


if __name__=="__main__":
    check()
