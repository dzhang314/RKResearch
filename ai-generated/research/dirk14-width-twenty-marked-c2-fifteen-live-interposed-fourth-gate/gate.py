"""Actual third-row and fourth scalar/marked gate, exact fixtures."""
import sys
import sympy as S
mode=sys.argv[1]
x,d,h=S.symbols("x d h")
r=S.Rational(7,8)
Q=S.Poly(x*x-S.Rational(6,5)*x+S.Rational(3,10),x)
p=x*Q.as_expr()
J=lambda f:S.integrate(S.expand(f),(x,0,x))
I,H,IX=J(p),J(J(p)),J(x*J(p))
g=(S.Poly(x**6,x)*S.Poly(I,x).invert(Q))%Q
g0=g.nth(0)+r*g.nth(1); g1=g.nth(1)
def at(f,t):return S.cancel(f.subs(x,t))
def tdot(T,v):return S.cancel(sum(t*y for t,y in zip(T,v)))
def dots(T,clocks,f):return tdot(T,[at(f,t) for t in clocks])
def linear_integration(f,t,rho,rho6):
    a=S.Poly(f,x)
    return at(J(a.as_expr()),t)+rho*a.nth(5)+rho6*a.nth(6)
def row(clocks,rho,rho6=0):
    t=clocks[-1]
    if mode=="direct":
        L=[S.Poly(p*S.prod(x-y for y in clocks if y!=z),x) for z in clocks]
        return [S.cancel(linear_integration(f.as_expr(),t,rho,rho6)/f.eval(z)) for f,z in zip(L,clocks)]
    alphas=[S.expand(p*S.prod(x-z for z in clocks[:j])) for j in range(len(clocks))]
    T=[None]*len(clocks)
    for j in reversed(range(len(clocks))):
        rhs=linear_integration(alphas[j],t,rho,rho6)
        T[j]=S.cancel((rhs-sum(T[k]*at(alphas[j],clocks[k]) for k in range(j+1,len(clocks))))/
                      at(alphas[j],clocks[j]))
    return T
def rowside(clocks,T,rho):
    t=clocks[-1]
    Omega=S.cancel(at(H,t)-dots(T,clocks,I))
    W=S.cancel(at(IX,t)+rho/4-r*Omega-dots(T,clocks,x*I))
    rho6=S.cancel(dots(T,clocks,x**6)+g0*Omega+g1*W-t**7/7)
    return Omega,W,rho6
def interp(xlist,ylist):
    return S.cancel(sum(y*S.prod((x-w)/(a-w) for w in xlist if w!=a) for a,y in zip(xlist,ylist)))

def gates(b,c,k,Tfixed=None):
    a=S.Integer(1)
    clocks=[a,b,c]
    assert all(Q.eval(y)!=0 for y in clocks) and len(set(clocks))==3
    rho1=-at(J((x-1)**2*p),1)
    rho2=-at(J((x-1)*(x-b)*p),b)
    T1=row(clocks[:1],rho1)
    T2=row(clocks[:2],rho2)
    O1,W1,r61=rowside(clocks[:1],T1,rho1)
    O2,W2,r62=rowside(clocks[:2],T2,rho2)
    assert O1==0 and W1==-S.Rational(1,800)
    rhoL=interp(clocks[:2],[rho1,rho2/k])
    WL=interp(clocks[:2],[W1,W2/k])
    ht=S.symbols('hc')
    T3h=row(clocks,ht*at(rhoL,c))
    O3h,W3h,r63h=rowside(clocks,T3h,ht*at(rhoL,c))
    cal=S.Poly(W3h-ht*at(WL,c),ht)
    assert cal.degree()==1
    hc=-cal.nth(0)/cal.nth(1)
    T3=[S.cancel(y.subs(ht,hc)) for y in T3h]
    O3,W3,r63=[S.cancel(y.subs(ht,hc)) for y in (O3h,W3h,r63h)]
    r3=at(rhoL,c)*hc
    weights=[1,k,hc]; t_rows=[T1,T2,T3]
    OVs,WVs,RVs,R6Vs=[O1,O2,O3],[W1,W2,W3],[rho1,rho2,r3],[r61,r62,r63]
    interpQ=lambda vs: interp(clocks,[v/w for v,w in zip(vs,weights)])
    OL,R6L,TWL,TrL=(interpQ(OVs),interpQ(R6Vs),interpQ([tdot(T,WVs) for T in t_rows]),
                   interpQ([tdot(T,RVs) for T in t_rows]))
    assert S.degree(OL,x)==2
    dd,hh=(d,h) if Tfixed is None else Tfixed
    rv=h*at(rhoL,dd); sv=h*at(R6L,dd)
    T4=row(clocks+[dd],rv,sv)
    O4,W4,r64=rowside(clocks+[dd],T4,rv)
    assert S.cancel(r64-sv)==0
    E=[S.cancel(y) for y in (O4-h*at(OL,dd),W4-h*at(WL,dd),
                            tdot(T4,WVs+[h*at(WL,dd)])-h*at(TWL,dd),
                            tdot(T4,RVs+[h*at(rhoL,dd)])-h*at(TrL,dd))]
    if Tfixed is not None:E=[S.cancel(y.subs(h,hh)) for y in E]
    return hc,E

b,c,k=map(S.Integer,(2,3,1))
hc,E=gates(b,c,k)
assert hc==-S.Rational(81,89)
Qd=Q.eval(d); N=d*(d-1)*(d-b)*(d-c)*Qd
E0,E1=[S.Poly(S.cancel(Qd*e),h) for e in E[:2]]
A0,B0=E0.nth(0),E0.nth(1)
A1,B1=E1.nth(0),E1.nth(1)
P=lambda s:S.Poly(s,d,domain=S.QQ)
raw=P(S.expand(A1*B0-A0*B1))
P4=raw.exquo(P(d**3*(d-1)*(d-b)*(d-c)*Qd)).primitive()[1]
assert P4==P(40*d**4-255*d**3+546*d*d-729*d+810)
assert P4.count_roots(S.Rational(12,5),S.Rational(5,2))==1
assert P4.count_roots(S.Rational(17,5),S.Rational(7,2))==1
print("Rational fixture pays third-row head −81/89; scalar fourth quartic has two new real roots.")
for f in E[2:]:
    m=S.Poly(S.cancel(N*f),h)
    mark=P(S.expand(sum(m.nth(i)*(-A0)**i*B0**(2-i) for i in range(3))))
    assert mark.degree()==20 and P4.gcd(mark)==P(1)
print("Degree-preserving reduced scalar quartic is coprime to each actual marked polynomial.")

a,b,c,k,dd,hh=map(S.Integer,(1,14,15,16,16,18))
def red(x):
    n,m=x.as_numer_denom()
    return int(n)*pow(int(m)%19,-1,19)%19
hc,nr=gates(b,c,k,(dd,hh))
assert red(hc)==10 and [red(e) for e in nr]==[0]*4
assert all(red(Q.eval(y)) and red(y) for y in [a,b,c,dd])
assert len({red(y) for y in (a,b,c,dd)})==4
print("All four regular gates admit a nonpolar finite-field witness modulo 19; no real lift claimed.")
