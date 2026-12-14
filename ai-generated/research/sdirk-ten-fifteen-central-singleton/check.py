"""Exact arithmetic for the clean seventh-stage exclusion (Python 3, SymPy).

Coefficients in each list are in ascending powers. No tableau variable is
assumed integral or independently reduced modulo a prime.
"""
if not __debug__:
    raise RuntimeError("Run without Python optimization")

from sympy.polys.rings import ring
from sympy import ZZ, GF
from math import gcd,factorial
from functools import reduce
R,s,u=ring('s,u',ZZ)
z=R.zero

# Simultaneous arithmetic for the polynomial variables and the Gauss field.
class Q:
    """Basis 1, theta, theta^2, theta^3; theta^4 = 490 theta^2 - 46305.
    The central case uses only constants in the same arithmetic.
    """
    def __init__(self,a=0,b=0,c=0,d=0):self.c=(a,b,c,d)
    def __add__(self,y):
        if type(y)!=Q:return Q(self.c[0]+y,*self.c[1:])
        return Q(*(a+b for a,b in zip(self.c,y.c)))
    __radd__=__add__
    def __neg__(self):return Q(*(-x for x in self.c))
    def __sub__(self,y):return self+(-y)
    def __rsub__(self,y):return (-self)+y
    def __mul__(self,y):
        if type(y)!=Q:return Q(*(a*y for a in self.c))
        a,b,c,d=self.c; e,f,g,h=y.c
        b6=d*h; b5=c*h+d*g; b4=b*h+c*g+d*f+490*b6
        return Q(a*e-46305*b4,a*f+b*e-46305*b5,a*g+b*f+c*e+490*b4-46305*b6,a*h+b*g+c*f+d*e+490*b5)
    __rmul__=__mul__
    def __pow__(self,n):
        assert n >= 0
        if not n: return Q(1)
        if n==1: return self
        y=self**(n//2)
        return y*y if n%2==0 else y*y*self
    def __bool__(self):return any(self.c)
    def __repr__(self):return str(self.c)
    def div(self,den):
        v=Q(*(x//den for x in self.c))
        assert (v*den).c==self.c
        return v
    def inv(self):
        # Return numerator and rational denominator of the inverse.
        a,b,c,d=self.c
        conj=Q(a,-b,c,-d)
        x,_,y,_=(self*conj).c
        t=conj*Q(x+490*y,0,-y)
        N=x*x+490*x*y+46305*y*y
        assert N and (self*t).c==(N,0,0,0)
        return t,N
    def mod(self,x,p):return sum(k*x**i for i,k in enumerate(self.c))%p

def gcdq(f):
    return reduce(gcd,(int(v) for a in f.c for v in R(a).values()),0)
def quo(f,g):return Q(*(R(a).exquo(g) for a in f.c))
def norm(f):return quo(f,R(gcdq(f)))
def deg(f,idx=0):return max(R(c).degree(idx) for c in f.c)
def det(cols):
    if len(cols)==1:return cols[0][0]
    return sum((c[0]*((-1)**i)*det([d[1:] for j,d in enumerate(cols) if j!=i]) for i,c in enumerate(cols) if c[0]),z)
def solve(cols):
    # Primitive adjugate, with the removed factor returned for checking.
    vals=[]
    for i in range(5):
        vals += [[det(cols[:i]+[[int(k==l) for k in range(5)]]+cols[i+1:]) for l in range(5)]]
    gg=reduce(lambda a,b:a.gcd(b),sum(vals,[]))
    return [[v.exquo(gg) for v in row] for row in vals],gg

def J(f):
    # J = integral from -1 to X, minus the identity.
    g=[z]+[c.exquo(R(i+1)) for i,c in enumerate(f)]
    g[0]=-sum(c*(-1)**i for i,c in enumerate(g))
    return [x-y for x,y in zip(g,f+[z])]
def hom(f,x,y):
    return sum(x**i*y**(len(f)-1-i)*c for i,c in enumerate(f))
def val(f,x):return hom(f,x,1)
def det3(a,b,c):
    return a[0]*(b[1]*c[2]-b[2]*c[1])+a[1]*(b[2]*c[0]-b[0]*c[2])+a[2]*(b[0]*c[1]-b[1]*c[0])
def resultant(C,F):
    # Represent c times multiplication by x modulo C, c = leading coefficient.
    # For n = deg F the columns have extra factors c^n, c^(n+1), c^(n+2).
    # The resultant needs just c^n times the determinant without these factors.
    c=C[3]
    assert c
    def step(v):return [-C[0]*v[2],c*v[0]-C[1]*v[2],c*v[1]-C[2]*v[2]]
    v=[F[-1],Q(),Q()];power=Q(1)
    for a in F[-2::-1]:
        v=step(v); power*=c; v[0]+=power*a
    w=step(v)
    r=det3(v,w,step(w))
    cc,dd=c.inv()
    for _ in range(2*len(F)+1):r=(r*cc).div(dd)
    return r

def setup(f):
    # Transpose: (theta coefficients of bivariate polynomials) -> rows in s.
    A=[[Q() for _ in range(deg(f,1)+1)] for _ in range(deg(f)+1)]
    for k,a in enumerate(f.c):
        for (i,j),v in R(a).items():
            C=list(A[i][j].c)
            C[k]=int(v); A[i][j]=Q(*C)
    return A

def evalrows(F,x):
    return [Q(*(sum(a*b for a,b in zip(l,x)) for l in zip(*[m.c for m in row]))) for row in F]
def interpolate(Y):
    # Newton forward differences on 10,11,...; all divisions are exact.
    P=[]
    for i in range(len(Y)):
        P.append(Y[0].div(factorial(i)))
        Y=[a-b for a,b in zip(Y[1:],Y)]
    poly=[]
    for i in range(len(P)-1,-1,-1):
        poly=[a-b*(i+10) for a,b in zip([P[i]]+poly,poly+[Q()])]
    return poly
def buildres(C,F):
    assert deg(C)==3
    n=3*deg(F,1)+deg(C,1)*deg(F)
    C,F=setup(C),setup(F)
    vals=[]
    for t in range(10,11+n):
        x=[t**i for i in range(max(len(C[0]),len(F[0])))]
        vals.append(resultant(evalrows(C,x),evalrows(F,x)))
    pol=interpolate(vals)
    while pol and not pol[-1]:pol.pop()
    assert len(pol)==n+1
    for t in (3,4):  # independent of the interpolation points
        x=[t**i for i in range(max(len(C[0]),len(F[0])))]
        assert resultant(evalrows(C,x),evalrows(F,x)).c==val(pol,t).c
    return pol

def trim(F):
    while F and not F[-1]: F.pop()
    return F
def divide(F,g):
    c,d=g[-1].inv()
    Z=[]
    F=F[:]
    while len(F)>=len(g):
        r=(F[-1]*c).div(d)
        Z.append(r)
        for j in range(1,len(g)+1):F[-j]-=r*g[-j]
        assert not F.pop()
    assert not any(F)
    return Z[::-1]
def gcdp(a,b,p):
    a=trim(a[:]);b=trim(b[:])
    while b:
        while len(a)>=len(b):
            m=a[-1]*pow(b[-1],-1,p)%p
            for i in range(1,len(b)+1): a[-i]=(a[-i]-m*b[-i])%p
            trim(a)
        a,b=b,a
    return len(a)-1

def study(noncentral):
    print("Gauss coefficient field:", "quartic" if noncentral else "rational")
    theta=Q(0,1) if noncentral else Q()
    ga=7693-13*theta**2 if noncentral else Q(7168)
    B=1200*(theta+21)-ga
    # Normalized r: t=42c-21, Gauss polynomial t(t^4-490t^2+46305).
    Y=[ga-25200,ga]
    r=[Q(1)]
    for i,coef in enumerate([theta,theta**2-490,theta**3-490*theta,theta**4-490*theta**2+46305],1):
        r=[a*Y[0]+b*Y[1] for a,b in zip(r+[Q()],[Q()]+r)]
        r[0]+=coef*1200**i
    # The clean quotient has primitive from -1 equal to its endpoint value.
    marg=sum(B**(i+1)*ga**(4-i)*c*(60//(i+1)) for i,c in enumerate(r))
    edge=sum(ga**5*c*((-1)**(i+1))*(60//(i+1)) for i,c in enumerate(r))
    assert not (marg-edge-60*ga*hom(r,B,ga))
    def prim(l):
        gc=reduce(gcd,[gcdq(a) for a in l])
        return [quo(a,R(gc)) for a in l]
    d=u**3-4*u**2-u+2
    h=1+2*u-u**2
    F0=120*d
    f=[F0,240*(u-2)*(u*u+u-1),-120*(u-2)*(u-1)**2]
    j=J(f);k=J(j)
    eta=[h*(-f[1].exquo(R(2))+f[2].exquo(R(3))),F0-f[2].exquo(R(3))*(h+1)]
    def basis(f):return [[z]*i+f+[z]*(5-i-len(f)) for i in range(6-len(f))]
    cols=basis(f)+basis(j)
    M=det(cols)
    adj,gg=solve(cols)
    U=u**3*(u-1)**2*(u-2)
    Z3=4*u**3-12*u**2+3*u+2
    assert M==11059200000*U**2*Z3 and gg==46080000*U
    K0=prim([sum(a*b for a,b in zip(r,row)) for row in adj])
    K1=[sum(a*b for a,b in zip(k,row)) for row in adj]
    gc=reduce(lambda a,b:a.gcd(b),K1)
    assert gc==60*U
    K1=[Q(c.exquo(gc)) for c in K1]
    def moment(poly):return hom(poly,B,ga)*ga**(6-len(poly))
    m0,m1,m2,n0,n1,e,g=prim([moment(J([z]*i+f)) for i in (0,1,2)]+[moment(k),moment(J([z]+j)),moment(J(k)),moment(J(J([z]+f)))])
    W=g-n0*s
    # Rows for (t-s-2,1).
    def row(y):
        a=y[2]*W+(y[4]+val(y[:3],s))*e
        b=(y[1]+y[2]*(2*(s+1)))*W+val(y[3:],s+2)*e
        return a,b
    a0,b0=row(K0);a1,b1=row(K1)
    C=norm(a0*b1-a1*b0)
    C=quo(C,Z3)
    # Homogenized compatibility at row five, using the first interpolation row.
    def p5(a,b):
        D=a;T=a*(s+2)-b
        Delta=T-D*s
        E1=hom(eta,T,D)*W-Delta*e*(h*F0)
        E2=(W*D*D+(D*(s+2)-T)*Delta*e)
        Q5=E1*E2*val(j,s)-W*(W*hom(j,T,D)-Delta*e*hom(f,T,D))*val(eta,s)
        return norm(Q5)
    # Row six uses the other interpolation row; no rational substitutions.
    def p6(a,b):
        D=a;T=a*(s+2)-b
        Wn,Wd=W*n1-e*(m2-m1*s),W*n0+e*(m0*s-m1)
        H=(m2-m1*s)*D+T*(m0*s-m1)
        RR=(n1*D-T*n0)*(Wn-Wd*s)
        E3=hom(eta,Wn,Wd)*H-RR*(h*F0)
        E4=H*Wd*Wd+(Wd*(s+2)-Wn)*RR+(e+W)*(Wn-Wd*s)*(Wn*D-T*Wd)
        Q6=E3*E4*val(j,s)-(hom(j,Wn,Wd)*H-RR*hom(f,Wn,Wd))*H*val(eta,s)
        return norm(Q6)
    Q5=p5(a0,b0);Q6=p6(a1,b1)
    degrees=[(deg(F),deg(F,1)) for F in (C,Q5,Q6)]
    assert degrees==[(3,12),(10,41),(12,44)]
    print('  bidegrees of C, Q5, Q6:',degrees)
    r5=buildres(C,Q5);r6=buildres(C,Q6)
    E=setup(e)[0]
    print('  exact resultant degrees:',len(r5)-1,len(r6)-1)
    for c,i in [(0,30),(1,20),(2,10)]:
        for _ in range(i):
            r5=divide(r5,[Q(-c),Q(1)])
            r6=divide(r6,[Q(-c),Q(1)])
    # Rational rescaling keeps quotients in Z[theta] throughout division.
    for _ in range(14):
        r5=divide([v*210**10 for v in r5],E)
        r6=divide([v*210**10 for v in r6],E)
    assert (len(r5)-1,len(r6)-1)==(141,174)
    print("  removed u^30 (u-1)^20 (u-2)^10 e^14 exactly")
    P=1997
    JF,t,v=ring("t,v",GF(P))
    roots=[y for y in range(P) if (y**4-490*y*y+46305)%P==0] if noncentral else [0]
    assert len(roots)==(4 if noncentral else 1)
    for y in roots:
        assert gcdp([x.mod(y,P) for x in r5],[x.mod(y,P) for x in r6],P)==0
        assert r5[-1].mod(y,P)
        # Now handle e = 0 over the full cubic, not just its rational roots.
        def red(F):
            if type(F)!=Q:F=Q(F)
            return sum((JF.from_dict(R(a).to_dict())*pow(y,i,P) for i,a in enumerate(F.c)),JF.zero)
        dd,hh=red(F0),red(h)
        E,N,G=[red(i) for i in [e,n0,g]]
        assert E.degree(1)==3
        def unit(f):
            assert E.gcd(f)==1,(f,E.gcd(f))
        unit(N*dd*hh*red(M))
        x0,_,_=N.drop(0).gcdex(E.drop(0))
        S=(G*JF.from_dict({(0,j):a for (j,),a in x0.items()}))%E
        assert (S*N-G)%E==0
        c0,c1=[[red(c) for c in row] for row in [K0,K1]]
        unit(c0[1]*c1[2]-c0[2]*c1[1])
        def pair(c):
            return (c[1]+c[2]*(t+S))%E,(val(c[3:],t)-val(c[:3],S)*(S+2-t))%E
        a,b0=pair(c0);aa,bb=pair(c1)
        unit(b0.compose(t,S))
        G=(a*bb-aa*b0)%E
        a=(a*(t-S))%E
        ff,jj,eta0=[[red(c) for c in row] for row in [f,j,eta]]
        L=(-b0*(val(ff,t)*a+val(jj,t)*b0)*val(eta0,S)-(a*hh*dd+val(eta0,t)*b0)*((S+2-t)*a-b0)*val(jj,S))%E
        assert G.degree(0)==2
        assert L.degree(0)==5
        assert G.resultant(L).gcd(E.drop(0))==1
        print("  theta=%4d mod %d: coprime quotients; e=0 excluded" % (y,P))


def linear_openings(P):
    # u=1,2: the graph has degree at most one. Work over the clock quadratic.
    R,x,t=ring('x,t',GF(P))
    def inv(a):return pow(int(a)%P,-1,P)
    def v(f,x):return sum(a*x**i for i,a in enumerate(f))
    def J(f):
        h=[0]+[int(c)*inv(i+1)%P for i,c in enumerate(f)]
        h[0]=-v(h,-1)%P
        return [(a-b)%P for a,b in zip(h,f+[0])]
    def lift(f):return R.from_dict({(0,i):a for (i,),a in f.items()})
    L5=[-inv(252),5*inv(42),-5*inv(6),20*inv(9),-5*inv(2),1]
    nodes=[a for a in range(P) if v(L5,a)%P==0]
    assert len(nodes)==5
    for a in nodes:
        other=[y for y in nodes if y!=a]
        r0=R.one
        for b in other:r0*=x-b
        gamma=(sum(int(y)*inv(i+1) for (i,j),y in r0.items())*inv(2*sum(int(y)*a**i for (i,j),y in r0.items())))%P
        b=(a*inv(gamma)-1)%P
        r=lambda X:sum(int(c)*(gamma*(X+1))**i for (i,j),c in r0.items())
        for u in [1,2]:
            s=2-u;h=s+1
            f=[1,s]
            m0,m1,m2=[v(J([0]*i+f),b)%P for i in range(3)]
            e=v(J(J(J(f))),b)%P
            assert e
            def A(X):return (X-s)*inv(h)
            def k(X):return 1+(s-X+2)*A(X)
            def U(X):return X*(X-u)*(X-2*u)
            def U0(X):
                z0=r(0);z1=r(u)*inv(v(f,u));z2=r(2*u)*inv(v(f,2*u))
                return (z0*(X-u)*(X-2*u)-2*z1*X*(X-2*u)+z2*X*(X-u))*inv(2*u*u)
            def CI(X,ratio,Z):return r(X)-Z*U0(X)+U0(s)*ratio*(Z-v(f,X))
            def F(X,ratio,Z):
                p=(2*X**2-X+1)*inv(4) if u==1 else X**2+inv(4)
                alpha=-1 if u==1 else -25*inv(4)
                d=Z-1-2*X+X**2
                return X**3-(X**4-1)*inv(4)+u*((X-1)*d+X*(Z*inv(h)-1))-u*u*d-Z*p-alpha*ratio*(Z-v(f,X))
            # substitute Z=v*K into P and F
            F0=F(t,k(t),0); F1=F(t,k(t),k(t))-F0
            P0=CI(t,k(t),0); P1=CI(t,k(t),k(t))-P0
            F0=F0.exquo(t-s);F1=F1.exquo(t-s)
            for val in (0,u,2*u):
                if val != s:
                    assert F1.compose(t,R(val)) and (-F0*k(t)-F1*v(f,t)).compose(t,R(val))==0
            T=(F0*P1-F1*P0)
            deg=T.degree(1)
            T=T.exquo(k(t)*U(t))
            assert deg==7 and T.degree(1)==2
            def invert(Z):
                g,h,d=Z.drop(0).gcdex(T.drop(0))
                assert d==1,(Z,d)
                return lift(g)
            V=(-F0*invert(F1))%T
            H=m2-(s+t)*m1+s*t*m0
            M=(e*(x-s)*(x-t)*invert(H))%T
            K=(k(x)+(1+h)*M)%T
            Z=(V*K)%T
            d5=(V*k(t)-v(f,t))%T
            N65=(M*(Z-v(f,x))*invert(A(t)*d5))%T
            L=(F(x,K,Z)+N65*U(t))%T
            B=CI(x,K,Z)%T
            W=(x-s)*(x-t)
            assert L.rem(W)%T==0
            assert B.rem(W)%T==0
            L=L.quo(W)%T;B=B.quo(W)%T
            RR=L.resultant(B)
            assert L.degree(0)==B.degree(0)==2 and T.drop(0).gcd(RR)==1
        print("  a=%4d mod %d: both linear openings excluded" % (a,P))


study(False)
study(True)
for prime in (313,1997):
    linear_openings(prime)
print("PASS: no arithmetic opening before a clean seventh stage.")
