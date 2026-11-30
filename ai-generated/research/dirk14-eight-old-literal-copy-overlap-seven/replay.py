"""Distinct late nodes with one true old copy overlap; exact local row gates."""
import sympy as S
from collections import namedtuple
Y,Z=S.symbols("Y Z")
Q=S.Rational
Row=namedtuple("Row","t h read")
def integ(f,t):
    p=S.Poly(f,Y)
    return S.expand(sum(a*t**(k[0]+1)/(k[0]+1) for k,a in p.terms()))
def interp(xs,vs):
    return S.cancel(sum(v*S.prod((Y-a)/(x-a) for j,a in enumerate(xs) if i!=j)
                        for i,(x,v) in enumerate(zip(xs,vs))))
def row(nodes, term):
    t=nodes[-1]
    # Target on interpolation-degree scalar polynomials:
    # read f = J f + h multiplied by the supplied graded coefficient selection.
    def state(f):return term(S.Poly(f,Y),t)
    num=S.prod(Y-a for i,a in enumerate(nodes) if i!=1)
    den=num.subs(Y,1)
    h=S.cancel(integ(num,t)/(6*den-state(num)))
    assert h!=0
    def rd(f):
        p=S.Poly(f,Y)
        assert p.degree()<len(nodes)
        return S.cancel(integ(p,t)+h*state(p))
    assert S.cancel(rd(num/den)/6-h)==0
    return Row(t,h,rd)
def test(r,u,detail=False):
    def term(p,t):return 0
    rrow=row([0,1,r],term)
    hull=lambda nodes:S.prod(Y-v for v in nodes)
    e3=S.cancel(-integ(hull([0,1,r]),r)/rrow.h)
    assert e3==3*(r-1)*(r-2)
    tr3=lambda p,t:e3*p.nth(3)
    urow=row([0,1,r,u],tr3)
    def sca(R,j,nodes):
        f=S.rem(Y**j,hull(nodes),Y)
        return S.cancel((R.read(f)-R.t**(j+1)/(j+1))/R.h)
    P=interp([r,u],[sca(rrow,4,[0,1,r]),sca(urow,4,[0,1,r,u])])
    pr=interp([0,1,r],[0,0,rrow.h])
    pu=interp([0,1,r,u],[0,0,rrow.h,urow.h])
    R=interp([r,u],[rrow.read(pr)/rrow.h,urow.read(pu)/urow.h])
    def t4(p,t):return e3*p.nth(3)+P.subs(Y,t)*p.nth(4)
    zrow=row([0,1,r,u,Z],t4)
    hp=hull([0,1,r,u])
    pz=pu+(zrow.h-pu.subs(Y,Z))*hp/hp.subs(Y,Z)
    nd=S.cancel(zrow.read(pz)/zrow.h-R.subs(Y,Z))
    fac=S.factor(nd)
    if detail: print("r,u",r,u,"lambda,P,Q",e3,S.factor(P),S.factor(R),"h(r,u,z)",rrow.h,urow.h,S.factor(zrow.h),flush=True)
    n,d=S.fraction(nd)
    numer=S.factor_list(n)[1]
    sf=[(S.factor(pp),m) for pp,m in numer if S.degree(pp,Z)>1 or not any(pp.subs(Z,w)==0 for w in [0,1,r,u])]
    if detail: print("gate",fac,"nontrivial",sf,flush=True)
    return sf

def make5():
    r,u,z=Q(3,2),Q(2),Q(42,23)
    E3=Q(-3,4); P=3*(6*Y-37)/40; Q1=23*(2*Y-3)/40
    tr3=lambda p,t:E3*p.nth(3)
    tr4=lambda p,t:tr3(p,t)+P.subs(Y,t)*p.nth(4)
    xs=[S.S.Zero,S.S.One,r,u,z]
    once=lambda p,t:0
    aa=[row(xs[:3],once),row(xs[:4],tr3),row(xs,tr4)]
    H=[0,0,*[a.h for a in aa]]
    tabs=[[S.S.Zero],[Q(1,2),Q(1,2)]]
    for j,a in enumerate(aa,2):
        tap=[a.read(interp(xs[:j+1],[int(i==k) for i in range(j+1)])) for k in range(j+1)]
        tabs.append(tap)
    return xs,H,tabs,E3,P,Q1

def sixth(w0=None):
    xs,H,old,E3,P,Q1=make5()
    d=S.Symbol("d")
    if w0 is None:
        w=S.Symbol("w")
    else:
        w=w0
    L=[interp(xs,[int(i==j) for i in range(5)]) for j in range(5)]
    q=interp(xs,H)
    a4=lambda f:E3*S.Poly(f,Y).nth(3)+P.subs(Y,w)*S.Poly(f,Y).nth(4)
    h=S.cancel((integ(L[1],w)-d*L[1].subs(Y,w))/(6-a4(L[1])))
    e=S.cancel(integ(q,w)+h*(a4(q)-Q1.subs(Y,w))+d*(h-q.subs(Y,w)))
    return h,e
def polycoeff(p,k):
    return S.Poly(p,Y).nth(k)
def make6(diag):
    xs,H,tabs,E3,P,Q1=make5()
    w=Q(6,5)
    ds=S.Symbol("d")
    h,e=sixth(w)
    assert S.cancel(e.subs(ds,diag))==0
    h=S.cancel(h.subs(ds,diag))
    assert h!=0
    op=lambda f:E3*polycoeff(f,3)+P.subs(Y,w)*polycoeff(f,4)
    L=[interp(xs,[int(i==j) for i in range(5)]) for j in range(5)]
    new=[S.cancel(integ(p,w)+h*op(p)-diag*p.subs(Y,w)) for p in L]+[diag]
    xs+=[w];H+=[h];tabs+=[new]
    sc0=lambda n,k:sum(a*x**k for a,x in zip(tabs[n],xs))
    C=interp(xs[2:],[(sc0(i,5)-xs[i]**6/6)/H[i] for i in range(2,6)])
    R=interp(xs[2:],[sum(a*x*p for a,x,p in zip(tabs[i],xs,H))/H[i] for i in range(2,6)])
    G=[0,Q(1,6),0,0,0,0]
    for i,a in enumerate(tabs):
        t=xs[i];g=G[i];h=H[i]
        assert [sc0(i,k) for k in range(6)]==[t,t*t/2,t**3/3+g,t**4/4+Q(3,2)*g+E3*h,
                    t**5/5+Q(9,5)*g+P.subs(Y,t)*h,t**6/6+2*g+C.subs(Y,t)*h]
        assert sum(q*x for q,x in zip(a,G))==Q(g,2)+h
        assert sum(q*x for q,x in zip(a,H))==h*Q1.subs(Y,t)
        assert sum(q*x*y for q,x,y in zip(a,xs,H))==h*R.subs(Y,t)
    return xs,H,tabs,E3,P,Q1,C,R

def seventh(diag):
    xs,H,tabs,E3,P,Q1,C,R=make6(diag)
    t,d=S.symbols("t d")
    vals=lambda f:E3*polycoeff(f,3)+P.subs(Y,t)*polycoeff(f,4)+C.subs(Y,t)*polycoeff(f,5)
    L=[interp(xs,[int(i==j) for i in range(6)]) for j in range(6)]
    p=interp(xs,H)
    q=interp(xs,[a*b for a,b in zip(xs,H)])
    h=S.cancel((integ(L[1],t)-d*L[1].subs(Y,t))/(6-vals(L[1])))
    E0=S.cancel(integ(p,t)+h*(vals(p)-Q1.subs(Y,t))+d*(h-p.subs(Y,t)))
    E1=S.cancel(integ(q,t)+h*(vals(q)-R.subs(Y,t))+d*(t*h-q.subs(Y,t)))
    sub=S.cancel(E1-t*E0)
    aff=S.Poly(sub,d)
    assert aff.degree()==1
    d0=S.cancel(-aff.nth(0)/aff.nth(1))
    re=S.cancel(E0.subs(d,d0))
    nn,dd=S.fraction(re)
    return d0,E0,E1,h,aff,re,L,vals

def exact_prefix():
    r,u,z=Q(3,2),Q(2),Q(42,23)
    assert test(r,u)==[(23*Z-42,2)]
    W=S.Symbol("w")
    d=S.Symbol("d")
    hh,ee=sixth()
    base=100*d*d-135*d*W+84*d+23*W*W-42*W
    assert S.Poly(S.cancel(ee/base),d).degree()==0
    factor=S.cancel(ee/base).subs(W,Q(6,5))
    assert factor!=0 and S.diff(base,d).subs({W:Q(6,5),d:Q(-9,50)})!=0
    xs,H,tabs,E3,P,Q1,C,R=make6(Q(-9,50))
    assert xs==[0,1,r,u,z,Q(6,5)] and H[-1]==Q(2328,11875)
    assert all(a!=0 for a in H[2:])
    t=S.Symbol("t")
    f=315*t*t-46762*t+78708
    a,b=Q(170269,100000),Q(170271,100000)
    assert f.subs(t,a)*f.subs(t,b)<0 and S.diff(f,t).subs(t,b)<0
    assert all(a>x or b<x for x in xs)
    qf=S.Poly(f,t,domain=S.QQ)
    def red(value):
        n,h=S.fraction(S.cancel(value))
        pn,pd=S.Poly(n,t,domain=S.QQ),S.Poly(h,t,domain=S.QQ)
        inv=S.invert(pd,qf)
        assert (inv*pd).rem(qf)==S.Poly(1,t,domain=S.QQ)
        return (pn*inv).rem(qf).as_expr()
    d0,E0,E1,h,aff,rem,L,vals=seventh(Q(-9,50))
    pp=S.factor(S.fraction(rem)[0]/(t**3*(t-2)*(2*t-3)*(5*t-6)*(23*t-42)*f**2))
    assert pp==7
    assert red(aff.nth(1))!=0
    assert red(E0.subs(d,d0))==red(E1.subs(d,d0))==0
    h7=red(h.subs(d,d0));d7=red(d0)
    assert red(1/h7) and d7==0
    row=[red(integ(p,t)+h7*vals(p)-d7*p.subs(Y,t)) for p in L]+[d7]
    xs+=[t];H+=[h7];tabs+=[row]
    G=[Q(0),Q(1,6),*([Q(0)]*5)]
    # Work modulo the actual quadratic in all reads, including the final row.
    # Fit the three top ratios at the five genuine off-copy contacts.
    sca=lambda i,j:red(sum(a*x**j for a,x in zip(tabs[i],xs)))
    read=lambda i,p:red(sum(a*x**p*h for a,x,h in zip(tabs[i],xs,H)))
    Ts=[[red((sca(i,6)-xs[i]**7/7)/H[i]) for i in range(2,7)],
        [red(read(i,2)/H[i]) for i in range(2,7)],
        [red(read(i,3)/H[i]) for i in range(2,7)]]
    labs=xs[2:]
    top=[S.Poly(interp(labs,V),Y).degree() for V in Ts]
    assert top==[4,4,4]
    hull=S.prod(Y-v for v in labs)
    # No CAS proof of order uses interpolation in these targets; check
    # their actual coefficients after exact field reduction in Y.
    def pol_y(p):
        pp=S.Poly(p,Y)
        return S.Poly.from_dict({m:red(v) for m,v in pp.terms()},(Y,)).as_expr()
    tops=[pol_y(interp(labs,V)+hull) for V in Ts]
    assert all(S.Poly(p,Y).degree()==5 for p in tops)
    for i,actual in enumerate(tabs):
        assert len(actual)==i+1
        x,h,g=xs[i],H[i],G[i]
        target=[x,x*x/2,x**3/3+g,x**4/4+Q(3,2)*g+E3*h,
                x**5/5+Q(9,5)*g+P.subs(Y,x)*h,x**6/6+2*g+C.subs(Y,x)*h,
                x**7/7+Q(15,7)*g+tops[0].subs(Y,x)*h]
        assert [sca(i,j) for j in range(7)]==[red(v) for v in target]
        assert red(sum(a*g0 for a,g0 in zip(actual,G)))==red(g/2+h)
        assert [read(i,j) for j in range(4)]==[red(h*p.subs(Y,x)) for p in (Q1,R,tops[1],tops[2])]
    print("Exact fifth clock 42/23 pays the genuine quadratic marked gate.")
    print("Exact sixth clock 6/5, self tap -9/50, h=2328/11875; free real branch derivative nonzero.")
    print("Exact seventh clock in (1.70269,1.70271), 315Y^2-46762Y+78708=0; all denominators invert modulo it.")
    print("Seven causal rows, seven distinct labels, five live diffuse contacts; all 84 original scalar and marked reads.")
    return xs,H,tabs,red
if __name__=="__main__":
    exact_prefix()
