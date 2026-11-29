"""Field-exact logic plus outward enclosures for a paid first high row.

No high residual is pronounced zero merely because its ball contains zero.
See README for the two quadratic eliminants, reconstruction and contact proof.
"""
import importlib.util
import itertools
import json
import sys
from math import prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
RESEARCH = Path(sys.argv[1]).resolve() if len(sys.argv)>1 and not sys.argv[1].startswith("--") else HERE.parent
SRC = RESEARCH/"dirk14-twenty-repeated-pair-gates/replay.py"
SPEC = importlib.util.spec_from_file_location("d14_lower_band", SRC)
if not SRC.is_file():
    SRC = HERE.parent/"dirk14-twenty-repeated-pair-gates/replay.py"
    SPEC = importlib.util.spec_from_file_location("d14_lower_band", SRC)
assert SPEC is not None and SPEC.loader is not None
d = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(d)

b, nz, dot, fit, hull, coeff = d.b, d.nz, d.dot, d.fit, d.hull, d.coeff
Ball, Poly, Mat, X, Z, Q = d.Ball, d.Poly, d.Mat, d.X, d.Z, d.Q


def bracket(p, lo, hi, bits_of_decimal=83):
    """Select an actual real root by two rational strict signs."""
    lo, hi = Q(lo), Q(hi)
    sa, sb = [d.prev.signed(p(b(q))) for q in (lo, hi)]
    assert sa*sb == -1
    while hi-lo > Q(1,10**bits_of_decimal):
        m = (lo+hi)/2
        sm = d.prev.signed(p(b(m)))
        if not sm:
            break
        if sm==sa:
            lo=m
        else:
            hi=m
    lo, hi = b(lo), b(hi)
    o=(lo+hi)/2+Ball(0,((hi-lo)/2).upper())
    nz(p.derivative()(o))
    return o, sa, sb


def first():
    y, g, h, low, a, hi, e = d.early(b("-1/12"))
    pp, qq, cc, rr, la, kap = e
    nz(la)
    nz(coeff(cc,3))
    idx=[0,1,2,4,5,6,7]
    p=fit([y[i] for i in idx], [h[i]+kap*g[i] for i in idx])
    M=hull([y[i] for i in idx])
    D0,S0,T0=hi
    qs,ls,bs,vs=[],[],[],[]
    for j,K in enumerate((qq,rr,S0,T0)):
        q,r=divmod(X**j*p,M)
        L=K+kap-la*coeff(r,3)-pp*coeff(r,4)-cc*coeff(r,5)-D0*coeff(r,6)
        B,rem=divmod(p*L-r.integral(),M)
        assert all(0 in x for x in rem)
        qs.append(q)
        ls.append(L)
        bs.append(B)
        vs.append(coeff(D0,5)*coeff(r,6)-coeff(K,5))
    nz(vs[0])
    projection=lambda fs:[fs[i]-vs[i]/vs[0]*fs[0] for i in range(1,4)]
    u,q,l,b0=map(projection,([X**j for j in range(4)],qs,ls,bs))
    # In the three-dimensional quotient use its last coordinate as pivot.
    par=[]
    for i in (0,1):
        par.append((l[i]*u[2]-u[i]*l[2],
                    l[i]*q[2]+b0[i]*u[2]-u[i]*b0[2]-q[i]*l[2],
                    b0[i]*q[2]-q[i]*b0[2]))
    A,B,C=par[0]
    AA,BB,CC=par[1]
    Aeta=AA*B-A*BB
    Beta=A*CC-AA*C
    F=A*Beta**2+B*Beta*Aeta+C*Aeta**2
    t,s1,s2=bracket(F,"6.63860245359591855172075081103225193474",
                        "6.63860245359591855172075081103225193476",112)
    nz(A(t))
    eta=Beta(t)/nz(Aeta(t))
    ht=nz(p(t)+eta*nz(M(t)))
    E=[t**j*eta+qj(t) for j,qj in enumerate(qs)]
    V=[u0(t)+eta*l0(t) for u0,l0 in zip(bs,ls)]
    O=projection(E)
    Bv=projection(V)
    rho=Bv[2]/nz(O[2])
    theta=(rho*E[0]-V[0])/vs[0]
    mu=theta*t/nz(ht-theta*t*t)
    U=nz(1+mu*t)
    assert all(0 not in 1+mu*z for z in y)
    assert all(0 not in t-z for z in y)
    assert all(0 in u0+mu*ht*v0/(t*U)-rho*e0
               for u0,v0,e0 in zip(V,vs,E))
    print("Strict first high entrance signs:",s1,s2)
    print("Paid row-9 literal t,h,mu,diagonal:",*[f.str(23) for f in (t,ht,mu,rho)])
    return y,g,h,low,a,hi,e,t,ht,mu


def geometry(y,h,t,ht,mu):
    idx=[3,2,4,5,6,7]
    ys=[y[i] for i in idx]+[t]
    hs=[h[i] for i in idx]+[ht]
    hs[0]/=2
    K=hull(ys)
    ell=[u*(1+mu*u)/(nz(v)*nz(K.derivative()(u))) for u,v in zip(ys,hs)]
    jac=[]
    for j in range(7):
        qi=d.S.Poly(d.S.jacobi(j,1,1,2*d.prev.a.X-1),d.prev.a.X)
        jac.append(Poly([b(qi.nth(k)) for k in range(j+1)]))
    p=sum((jac[6](X*u)*v for u,v in zip(ys,ell)),Poly([0]))
    s,ls,hsn=bracket(p,".077752844135715395590", ".077752844135715395613",92)
    nz(s)
    T=sum((jac[j]*(sum((ll*jac[j](s*u) for ll,u in zip(ell,ys)),Z)/
                   (s**5*d.sqnorm(j))) for j in range(6)),Poly([0]))
    gamma=nz(T[5])
    bins=[(".119",".121"),(".334",".337"),(".572",".575"),
          (".779",".783"),(".930",".933")]
    rts=d.boxes(T,bins,71)
    seq=[4,3,2]
    full=[Z,*[s*u for u in ys],*[rts[j] for j in seq],b(1),rts[0],rts[1]]
    assert len(full)==14
    assert all(0 not in t-u for i,t in enumerate(full) for u in full[:i])
    M=[nz(hull(full[:i]+full[i+1:]).integral()(b(1))) for i in range(14)]
    W=[nz(v/prod(nz(t-u) for j,u in enumerate(full) if i!=j))
       for i,(t,v) in enumerate(zip(full,M))]
    print("Strict scale signs:",ls,hsn,"s:",s.str(24))
    print("Five real simple density roots:",[v.str(15) for v in rts])
    print("14 signed cardinal masses remain live:", "".join("+" if z>0 else "-" for z in W))
    # Remainder condition q=J6 is obtained by the exact bracket, not q-box testing.
    return s,full,M,W,gamma


def literal():
    y0,g0,h0,low,early,hi,e,t,ht,mu=first()
    s,full,M,W,gamma=geometry(y0,h0,t,ht,mu)
    y=y0+[t,*[u/s for u in full[8:11]]]
    g=g0+[Z]*4
    h=h0+[ht,*[nz(-u*nz(1+mu*u/s)/(gamma*m)) for u,m in zip(full[8:11],M[8:11])]]
    wf=[W[0],W[1]/2,W[2],W[1]/2,*W[3:11]]
    xx=[1-s*q for q in y]
    a,c=1-full[12],1-full[13]
    B=hull([Z,a,c])
    F=B*B
    sg=[F.derivative()(u) for u in xx]
    fv=[F(u) for u in xx]
    nz(sg[-1])
    fac,DH,(S1,T1)=d.late_factor(y0,g0,h0,hi,e,mu)
    ff=d.features(y,g,h)
    mat=[r+[Z]*4 for r in early]+[[Z]*12 for _ in range(4)]
    Eall=[]
    for i in range(8,12):
        m=i+1
        q,v,z=y[i],h[i],nz(1+mu*y[i])
        targets=low(q,g[i],v)+[q**7/7+v*DH(q)/z,v*S1(q)/z,v*T1(q)/z]
        tap_features=[0,1,2,3,4,5,9,6,7] if i==8 else list(range(m))
        mat[i][:m]=d.prev.sol([ff[k][:m] for k in tap_features],[targets[k] for k in tap_features])
        if i==8:
            assert all(0 in dot(mat[i],v0)-t0 for v0,t0 in zip(ff,targets))
        E,V=fac(q,v)
        Eall.append(E)
        if i in (9,10):
            minors=[Mat([[col[k] for col in [*Eall,V]] for k in rows]).det()
                    for rows in itertools.combinations(range(4),i-6)]
            nn=max(minors,key=lambda q:abs(q.mid()))
            print(f"Reverse row {i+1} strict remaining minor:",nz(nn).str(18))
    nz(Mat(Eall).det())
    rev=[[s*wf[j]*mat[j][i]/nz(wf[i]) for j in range(12)] for i in range(12)]
    for i,row in enumerate(rev):
        row[-1]+=(fv[i]-dot(row,sg))/sg[-1]
    for i in range(12):
        de=[wf[j]*rev[j][i]/(s*wf[i]) for j in range(12)]
        assert all(0 in dot(de,v)-u for v,u in zip(ff[:9],low(y[i],g[i],h[i])))
    assert all(0 in dot(v,sg)-u for v,u in zip(rev,fv))
    old=json.loads((RESEARCH/"dirk13-two-free-copy-eight-bank/generic-eight.json").read_text())
    rat=c/nz(a)
    def cp(v):
        p,q=map(Poly,v)
        return p(rat)/nz(q(rat))
    A=[[a*cp(v) for v in rr]+[Z]*12 for rr in old["A"]]
    D=[[cp(v)/a**j for v in rr] for j,rr in enumerate(old["D"])]
    xs=[a*cp(v) for v in old["c"]]
    rev=[rr[::-1] for rr in rev[::-1]]
    xx.reverse()
    wf.reverse()
    for x,row in zip(xx,rev):
        lam=[x**(j+1)/(j+1)-dot(row,[u**j for u in xx]) for j in range(6)]
        A.append([dot(lam,col) for col in zip(*D)]+row)
    cc=xs+xx
    bb=[W[11],Z,Z,Z,Z,W[12],Z,W[13]]+wf
    assert all(A[i][j].is_zero() for i in range(20) for j in range(i+1,20))
    assert all(0 in sum(row,Z)-u for row,u in zip(A,cc))
    assert sum(0 not in w for w in bb)==15
    assert all(0 in dot(bb,[u**j for u in cc])-b(1)/(j+1) for j in range(14))
    star=[u**6 for u in cc]
    inner=[x**2*dot(row,star) for x,row in zip(cc,A)]
    mix=nz(980*dot(bb,[x**3*dot(row,inner) for x,row in zip(cc,A)])-1)
    print("Strict ordinary order-fourteen failure:",mix.str(24))
    return A,bb


if __name__=="__main__":
    pair=literal()
    if "--all-trees" in sys.argv:
        d.all_trees(*pair)
