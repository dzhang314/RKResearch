"""Single physical B6 with two grade-seven modes but only one true residue at V7."""
from pathlib import Path
import sys
root=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(root/'erk12-beta-virtual-six-two-family-entrance'))
from head6 import *
sys.path.insert(0,str(root/'erk12-beta-virtual-five-paid-mode'))
from mode import F,FP,FQ,alg,I
from pole import bracket,derivative
from fractions import Fraction as QF
from functools import lru_cache
X=s.Symbol('X');P=lambda u:s.Poly(u,X,domain=s.QQ)
E=Q(1,2); x=E/2; y=E/4; z=7*E/10
B7fix=[x,y,z,*map(Q,['9/50','57/100','81/100','97/100'])]
EPS=Q(1,10**14)
def co(p):return P(p).all_coeffs()[::-1]
def p0(p):
    return sum(a/Q(i+1)for i,a in enumerate(co(p)))
def Mq(p):return p0(P(X*(X-E)*(1-X))*P(p))
def nod(c):return s.prod(P(X-u)for u in c)
def pol(v,q):
    g=q*0
    for a in v[::-1]:g=q*g+a
    return g
def pe(p,q):return pol(co(p),q)
def bqq(f,x):
    return QF(str(f.eval(x)))
def wm(N,L):
    v=co(N)
    return P(sum(X**i*sum(v[i+j+1]*L(P(X**j))for j in range(len(v)-i-1))for i in range(len(v)-1)))
def gauss():
    J=P(X**4-2*X**3+Q(14,11)*X**2-Q(3,11)*X+Q(1,66))
    assert all(not Mq(J*P(X**j))for j in range(5))
    return J,wm(J,Mq)
def aliases(G,T):
    return {v.monic()for c in s.Matrix(list(G.values())).T.nullspace()
            if (v:=P(sum(a*X**(size(t)-1)for a,t in zip(c,T,strict=True))))}
def ingress(J):
    A=[[C(E*Q(q))for q in r.split()]for r in rows]
    B=[C(E*Q(q))for q in weights.split()]
    G=tree(A,T6,H)
    assert all(eq(B,G[t])==C(E**size(t)/size(t))for t in T6)
    A.append(B)
    G=tree(A,T5,H);q=aliases(G,T5)
    assert len(q)==1 and not s.integrate(next(iter(q)).as_expr(),(X,0,x))
    for a in (x,y):
        G=tree(A,T5,H);A.append(solve(list(G.values()),[C(a**size(t)/size(t))for t in T5],H))
    G=tree(A,T6,H);q=aliases(G,T6)
    assert len(q)==1 and rankpairs(A,T6)==(10,11)
    Ix=s.integrate(next(iter(q)).as_expr(),(X,0,X))
    d=[[sum(r*u for r,u in zip(A[i],G[t]))-C(c**size(t)/size(t))for t in T6]
       for i,c in [(8,x),(9,y)]]
    assert rnk(d)==2 and all(not a and not b for t,a,b in zip(T6,*d,strict=True)if size(t)<=5)
    a0=P(X*(X-E))*J
    L=[Ix.subs(X,q)/a0.eval(q)for q in (x,y,z)]
    assert L[0]!=L[1]
    # Interpret the two real physical size-six error modes as
    # a0/P2 and a0, so the coefficient is affine in 1/P2.
    wx,wy=Q(1),Q(2)
    wz=1/(1/wy+(L[2]-L[1])/(L[0]-L[1])*(1/wx-1/wy))
    P2=P(s.interpolate([(x,wx),(y,wy),(z,wz)],X))
    assert P2.degree()==2 and P2.gcd(P2.diff()).degree()==0
    assert P2.gcd(J*a0*P(1-X)).degree()==0
    u=(1/wz-1/wy)/(1/wx-1/wy)
    A.append(solve(list(G.values()),[C(z**size(t)/size(t)+a0.eval(z)*(u*p/a0.eval(x)+(1-u)*q/a0.eval(y)))
                                    for t,p,q in zip(T6,*d,strict=True)],H))
    assert rankpairs(A,T6)==(11,11)
    assert all(P2.eval(c)and J.eval(c)for c in B7fix)
    print('Literal x/y mode independence, actual full rank 11 and causal z gate; quadratic P2:',P2.as_expr(),flush=True)
    return A,d,P2,a0

@lru_cache(None)
def lp(k):
    W=alg.MOD
    if not k:return 4
    return -sum(F(W[4-i])*lp(k-i)for i in range(1,k))-k*F(W[4-k])
def trace(z):
    return sum(Q(str(z.a[j]))*Q(str(lp(j).a[0]) if isinstance(lp(j),F)else lp(j))for j in range(4))
def bf(N,P2,J,t):
    return pe(P2,t)*EPS/(t*(t-E)*pe(J,t)*pe(N.diff(),t))
def wdec(A,d,P2,a0):
    G=tree(A,T6,H);M=list(G.values())
    powers=[solve(M,[C(Q(1,i)if size(t)==i else 0)for t in T6],H)for i in range(1,7)]
    w1=[C((p/a0.eval(x)-q/a0.eval(y))/(1/P2.eval(x)-1/P2.eval(y)))for p,q in zip(*d,strict=True)]
    w0=[p/C(a0.eval(x))-g/C(P2.eval(x))for p,g in zip(d[0],w1,strict=True)]
    g1,g0=[solve(M,a,H)for a in (w1,w0)]
    return powers,g1,g0

def row(c,powers,g1,g0,P2,a0):
    h0=pe(a0,c);h=h0/pe(P2,c)
    m=zip(*powers,g1,g0,strict=True)
    return [sum(c**(j+1)*r for j,r in enumerate(aa[:6]))+h*aa[6]+h0*aa[7]
            for aa in m]

def build():
    J,W=gauss()
    A,d,P2,a0=ingress(J)
    B7=nod(B7fix)
    R3=(-P2*P(1-X)*s.invert(B7*W,J)).rem(J)
    V=J+EPS*R3;N=B7*V
    assert (N*W+EPS*P2*P(1-X)).rem(J).is_zero
    assert V.gcd(V.diff()).degree()==0 and V.gcd(B7*J*P2*P(X*(X-E)*(1-X))).degree()==0
    alg.MOD=FP([FQ(str(v))for v in co(V)]);lp.cache_clear()
    t=F(FP([0,1]));bz=bf(N,P2,J,t)
    assert bz/bz==1
    br=[bf(N,P2,J,c)for c in B7fix]
    bc=s.Matrix(3,3,lambda i,j:[Q(0),E,Q(1)][j]**i)
    bb=s.Matrix([Q(1,i+1)-sum(q*c**i for q,c in zip(br,B7fix,strict=True))-trace(bz*t**i)for i in range(3)])
    b0,be,b20=bc.inv()*bb
    assert b0 and be and b20 and all(br)
    powers,g1,g0=wdec(A,d,P2,a0)
    for c in B7fix[3:]:
        A.append(pad(list(map(C,row(c,powers,g1,g0,P2,a0))),len(A)))
    Az=row(t,[list(map(lambda v:F(str(v)),a))for a in powers],list(map(lambda v:F(str(v)),g1)),
           list(map(lambda v:F(str(v)),g0)),P2,a0)
    assert sum(Az)==t
    A=[[Q(str(v))for v in r]for r in A]
    c=list(map(sum,A));b=[b0]+[Q(0)]*6+[be]+br
    az=Az
    p=[u*(1-v)for u,v in zip(b,c,strict=True)];pz=bz*(1-t)
    e=[(p[j]-sum(b[i]*A[i][j]for i in range(j+1,15))-(trace(bz*az[j])if j<11 else 0))/b20 for j in range(15)]
    ez=pz/b20
    assert sum(e)+trace(ez)==1
    for k in range(12):
        assert sum(q*v**k for q,v in zip(b,c,strict=True))+trace(bz*t**k)+b20==Q(1,k+1)
        if k<11:assert sum(q*v**k for q,v in zip(p,c,strict=True))+trace(pz*t**k)==Q(1,(k+1)*(k+2))
    # Actual P2 carrier; its global adjoint equation is not imposed here.
    U=P(X*(X-E))*N;Sp=P2
    S=[Sp.eval(0)/U.diff().eval(0)]+[Q(0)]*6+[Sp.eval(E)/U.diff().eval(E)]+[Sp.eval(q)/U.diff().eval(q)for q in B7fix]
    Sz=pe(Sp,t)/pe(U.diff(),t)
    assert all(S[i]for i in [0,7,*range(8,15)]) and Sz/Sz==1
    H0=[Q(0)]*8+[a0.eval(q)/P2.eval(q)for q in B7fix];Hz=pe(a0,t)/pe(P2,t)
    H1=[a*u for a,u in zip(c,H0,strict=True)]
    HW=[Q(0)]*8+[a0.eval(q)for q in B7fix];Hw=pe(a0,t)
    for k in range(6):
        for h,hz in [(H0,Hz),(HW,Hw)]:
            cf=[u*v**k for u,v in zip(h,c,strict=True)]
            assert not(sum(q*v for q,v in zip(b,cf,strict=True))+trace(bz*hz*t**k))
            if k<=4:assert not(sum(q*v for q,v in zip(p,cf,strict=True))+trace(pz*hz*t**k))
            if k<=3:assert not(sum(q*v for q,v in zip(S,cf,strict=True))+trace(Sz*hz*t**k))
    L=lambda P0:(P0*a0*s.invert(P2,U)).rem(U).nth(12)
    assert L(P(1))*L(P(X**2))!=L(P(X))**2
    L0=P(L(P(1))*X-L(P(X)))
    assert L0.degree()<2 and L0 and not L(L0) and L(P(X)*L0)
    print('Exact b/p moments, two actual grade-seven modes, and a non-quadratic V7 annihilator, separating from V8.',flush=True)
    return A,c,p,b,az,pz,bz,t,e,ez,b20,U,P2,a0,S,Sz,V,J,L0

def real(out):
    A,c,p,b,az,pz,bz,t,a,az2,b20,N0,P2,a0,S,Sz,V,J,L0=out
    intervals=[('8/100','9/100'),('26/100','27/100'),('73/100','74/100'),('91/100','92/100')]
    rc=[bracket(list(map(QF,map(str,co(J)))),QF(l),QF(h),155)for l,h in intervals]
    rr=[bracket(list(map(QF,map(str,co(V)))),QF(l),QF(h),155)for l,h in intervals]
    all0=list(map(lambda x:I(QF(str(x))),[0,E,1]+B7fix))+rc+rr
    assert all((u-v).sign()for i,u in enumerate(all0)for v in all0[i+1:])
    def v(p,q):return pol(list(map(QF,map(str,co(p)))),q)
    assert all(v(P2,q).sign()and v(J,q).sign()and v(N0.diff(),q).sign()for q in rr)
    # Two distinct authentic rational poles, with real intervals or a
    # negative discriminant, and no literal order-assumption here.
    discriminant=P2.discriminant()
    assert discriminant
    print('Disjoint true four moving real clocks:',*[q.show()for q in rr],'; nonzero endpoint mass',float(b20))
    return rr

if __name__=='__main__':real(build())
