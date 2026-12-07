"""Exact earlier-origin rank and both first-truthful scale obstructions."""
from itertools import permutations
from functools import lru_cache
import sympy as s
from flint import nmod_poly as Mod
X,x,Y,v,k,u,r=s.symbols("X x Y v k u r")
D=lambda t:3*t**2-15*t+20
P=X**2*(X-2)/4;B=(X-2)*P;H=s.integrate(B,X);J=5*H/4
K0=-X**2*(6*X**2-23*X+21)/12
Q=X*(X-1)*(X-2)*(X-x);IQ=s.integrate(Q,X);II=s.integrate(IQ,X)
xY=Y*(Y-2)*(2*Y-5)/D(Y)
C=6*Y**4-60*Y**3+225*Y**2-360*Y+200
Z=r*Y
eq=s.cancel((D(Z)*xY-Z*(Z-2)*(2*Z-5))*D(Y)/(Y*(r-1)))
S2=s.Poly(-eq,Y,r,domain=s.ZZ)
assert S2.degree_list()==(4,2)
# Actual changed-origin contribution at the next nontruthful b.
T0=X**2*(X-1)*(X-2)*(X-x)
h0=T0/X**2;kk=K0/X**2;d0=s.factor(12*h0.subs(X,2))
d1=s.factor(12*s.diff(h0,X).subs(X,2)+d0);d=d0+d1*(X-2);q=s.cancel((T0-K0*d)/B)
delta=u-B;h=5*(X-x)*delta/4;kk=J+h;ch=kk-(X+7)*u/4
G0=X*(X-2)*delta/4+(-5*X+6-x)*h/5
eta=((X-x)*(1-x)*X*u-(X-x)**2*B)/(2*x)
mu=(3*x**3-3*x**2-8*x-4)/(4*D(x))
expr=G0+x*eta-(x-2)*(u*q+ch*d)/(4*D(x))-mu*(X-1)*(X-x)*u
T=9*x**3-39*x**2+50*x-12
N=-6*X**2*x**2+18*X**2*x-8*X**2+9*X*x**3-21*X*x**2-8*X*x+20*X-18*x**3+66*x**2-60*x
assert s.cancel(expr-X*(x-X)*(4*T*u-X*(X-2)*N)/(16*D(x)))==0
assert s.gcd(s.cancel(T.subs(x,xY)).as_numer_denom()[0],s.cancel(N.subs(X,Y).subs(x,xY)).as_numer_denom()[0])==1
assert s.cancel((X*(X-2)*N/(4*T)).subs(X,1)-s.Rational(1,4))==0
M=(X-Y)*Q
P4=s.Poly(s.cancel(6*D(Y)*s.integrate(M,X).subs({X:r*Y,x:xY})/(Y**4*r*r*(r-1)**2)),Y,r,domain=s.ZZ)
assert P4.degree_list()==(4,2) and s.Poly(P4.as_expr(),Y).LC()==3*r*r
G=(X-x)*X*(X-2)*N
marker_cols=[X*G,IQ,X*IQ,M,X*M]
print("Exact changed-origin tap law without forcing a9,8=0; the repeated truth case has nonzero scalar guard T(x) and quartic second-truth nodal candidate.")
# Fit the three sixth-grade reads through the changed origin in the eighth row.
uv=(X-2)*v;chi=k-(X+7)*uv/4
simp=lambda f:s.factor(s.cancel(f))
def mom(f):
    t=s.Poly(f,X).nth
    return s.integrate(f,X)+(2*t(1)+s.Rational(4,3)*t(2)+(2-X)*t(3))*v+s.Rational(4,5)*t(4)*(chi-(s.Rational(4,3)+X**2-2)*v)
Fs=[K0,s.cancel(X*B-X*Q/4),s.cancel(X**5-X*Q)]
out=[mom(f)+g for f,g in zip(Fs,[v,-2*v/3,-X**6/6+8*v])]
rows=[]
for j,o in enumerate(out):
    assert s.cancel(s.diff(o,v).subs(X,2))==0
    de=simp(o.subs({X:2,v:0,k:J.subs(X,2)},simultaneous=True)/J.subs(X,2))
    dx=simp(o.subs({X:x,v:0,k:J.subs(X,x)},simultaneous=True)/J.subs(X,x))
    d=simp(de+(X-2)*(dx-de)/(x-2))
    qx=simp(s.diff(o,v).subs(X,x)/(x-2))
    o1=simp(o.subs({X:1,v:P.subs(X,1),k:J.subs(X,1)},simultaneous=True))
    q1=simp((o1-d.subs(X,1)*J.subs(X,1))/B.subs(X,1))
    # Unit u here extracts a homogeneous coefficient on the observed origin.
    assert s.cancel(o.subs({X:0,v:0,k:0},simultaneous=True))==0
    o0=simp(o.subs({X:0,v:-s.Rational(1,2),k:-s.Rational(5,4)*x},simultaneous=True)+[x*(x+7)/4,-x*x,0][j])
    q0=simp(o0+5*x*d.subs(X,0)/4)
    q=simp(q1*(X-x)*X/(1-x)+qx*(X-1)*X/((x-1)*x)+q0*(X-1)*(X-x)/x)
    rows.append((q,d))
for p in (1321,10000019):
    assert s.isprime(p)
    t=Mod([0,1],p);one=Mod([1],p);zero=Mod([0],p);iv=lambda a:pow(int(a)%p,-1,p)
    cv=lambda a:int(s.numer(a))*iv(s.denom(a))%p
    def py(f):return Mod([cv(c) for c in s.Poly(f,Y).all_coeffs()[::-1]],p)
    fixed=132*t**5-330*t**4+300*t**3-120*t*t+20*t-1
    nodes=[int(a) for a,m in fixed.roots() if m==1]
    assert fixed.degree()==5 and len(set(nodes))==5 and 0 not in nodes and 1 not in nodes
    def inv(z,f):
        if not isinstance(z,Mod):z=int(z)*one
        g,a,_=z.xgcd(f);assert g==one and (a*z)%f==one
        return a%f
    def rat(g,f):
        a,b=s.cancel(g).as_numer_denom()
        return py(a)*inv(py(b),f)%f
    def detmod(mat,f):
        @lru_cache(None)
        def rec(i,mask):
            if i==6:return one
            z=zero;sgn=1
            for j in range(6):
                if mask>>j&1:
                    z=(z+sgn*mat[i][j]*rec(i+1,mask^(1<<j)))%f
                    sgn=-sgn
            return z
        return rec(0,63)
    count=0
    for w in nodes:
        for z in [1]+nodes:
            if w==z:continue
            r0=z*iv(w)%p
            c4=py(C);g4=py(S2.as_expr().subs(r,r0))
            assert c4.degree()==4 and g4.degree()==4 and c4.gcd(g4).degree()==0
            f=py(P4.as_expr().subs(r,r0))
            assert f.degree()==4 and int(f[4])==3*r0*r0%p
            cols=[[rat(s.Poly(c,X).nth(i).subs(x,xY),f) for i in range(1,7)] for c in marker_cols]
            sc=w*inv(t,f)%f
            mark=[-sc,20*sc**2,-120*sc**3,300*sc**4,-330*sc**5,132*sc**6]
            mat=[[c[i] for c in cols]+[mark[i]%f] for i in range(6)]
            inv(detmod(mat,f),f)
            count+=1
    assert count==25
    print(f"{p}: all 25 ordered interior-first and distinct positive-second pairs exclude the common zero double primitive, and all 25 repeated-label quartic candidates fail the six-column marker.")
    # First truth stage 9 and b=Y stage 10: evaluate true rows in full C(Y) quotient.
    f=py(C);assert f.degree()==4
    xx=rat(xY,f)
    def er(g):
        a,b=s.cancel(g).as_numer_denom()
        def ev0(q):
            v0=zero
            for (i,j),c in s.Poly(q,X,x).terms():
                v0=(v0+cv(c)*t**i*xx**j)%f
            return v0
        return ev0(a)*inv(ev0(b),f)%f
    rr=[(er(a),er(b)) for a,b in rows]
    def mul(a,b):
        z=[zero]*(len(a)+len(b)-1)
        for i,c in enumerate(a):
            for j,d in enumerate(b):
                z[i+j]=(z[i+j]+c*d)%f
        return z
    def add(a,b):
        return [((a[i] if i<len(a) else zero)+(b[i] if i<len(b) else zero))%f for i in range(max(len(a),len(b)))]
    def scale(a,c):return [z*c%f for z in a]
    def ev(a):return sum([z*t**i for i,z in enumerate(a)],zero)%f
    def IP(a):return [zero]+[z*iv(i+1)%f for i,z in enumerate(a)]
    Qm=mul(mul([zero,one],[-one,one]),mul([-2*one,one],[-xx,one]))
    Mm=mul(Qm,[-t,one])
    Bm=[zero,zero,one,-one,one*iv(4)]
    Jm=scale(IP(Bm),5*iv(4));Jt=ev(Jm);Bt=ev(Bm)
    Km=[zero,zero,-21*iv(12)*one,23*iv(12)*one,-6*iv(12)*one]
    F1=add([zero]+Bm,scale(Mm,-iv(4)));F2=add([zero]*5+[one],scale(Mm,-1))
    assert not F1[5] and not F2[5]
    card=scale(Qm,inv(ev(Qm),f))
    def moment(F,v0,k0):
        uu=(t-2)*v0%f;ch=k0-(t+7)*uu*iv(4)%f
        return (ev(IP(F))+(2*F[1]+4*iv(3)*F[2]+(2-t)*F[3])*v0+4*iv(5)*F[4]*(ch-(4*iv(3)+t*t-2)*v0))%f
    def E(v0,k0):
        u0=(t-2)*v0%f
        vals=[(q*u0+d*k0)%f for q,d in rr]
        E2=(vals[2]-moment(F2,v0,k0)+t**6*iv(6)-8*v0)%f
        Gy=-Bt*moment(card,v0,k0)%f
        Au=4*iv(5)*(k0-Jt)%f
        Eu=(vals[1]+2*iv(3)*v0-moment(F1,v0,k0))%f
        Gx=(Eu-t*Gy)*inv(xx,f)%f;Go=(Au-Gx-Gy)%f
        E0=(vals[0]-v0-moment(Km,v0,k0)+(xx+7)*Gx*iv(4)+(5*xx+7)*Go*iv(4)-ev(Km)*Gy*inv(Bt,f))%f
        return [E0,E2]
    assert E(zero,zero)==[zero,zero]
    a,b=E(one,zero),E(zero,one)
    JJ=lambda z:(z**3*(3*z*z-15*z+20)*iv(48))%f
    markfun=lambda z:(z*(132*z**5-330*z**4+300*z**3-120*z*z+20*z-1))%f
    for w in nodes:
        ss=w*inv(t,f)%f
        de=markfun(2*ss)*inv(JJ(2*one),f)%f
        dx=markfun(xx*ss%f)*inv(JJ(xx),f)%f
        slope=(dx-de)*inv(xx-2,f)%f
        dm=lambda z:(de+(z-2)*slope)%f
        q0=5*xx*dm(zero)*iv(4)%f
        q1=(markfun(ss)-JJ(one)*dm(one))*4%f
        qp=(q0*(t-one)*(t-xx)*inv(xx,f)+q1*t*(t-xx)*inv(one-xx,f))%f
        mr=[(t-2)*qp%f,dm(t)]
        gd=f
        for i in range(2):gd=gd.gcd((a[i]*mr[1]-b[i]*mr[0])%f)
        assert gd.degree()==0
    print(f"{p}: the changed-origin true-ninth repeat has full quartic degree and guarded rank two with the actual marker for all five interior w.")
print("All eighth-row changed-origin cases excluded, whether first truth is stage 9 or stage 10; the five-active remaining case has nonzero repeated truthful Y at stage 9.")
