from math import factorial
from pathlib import Path
from runpy import run_path

# Reuse the exact pair-moment and finite-field helpers.
shared = run_path(str(Path(__file__).with_name("consecutive-check.py")))
field, quadratic, nodes, pair_data, value, s, x = (
    shared[k] for k in ("field", "quadratic", "nodes", "pair_data", "value", "s", "x")
)

P2=25*x*x-30*x+6
P10=(270000*x**10-900000*x**9+990000*x**8-102000*x**7-676100*x**6
     +614300*x**5-224360*x**4+21810*x**3+9090*x*x-2862*x+243)
a,u,Z=s.symbols("a u Z")
D=10*x*x-12*x+3
S=(12*x*x-15*x+4)/D
T=(15*x*x-20*x+6)/(5*D)
EE=s.expand((1-x*Z)**2*(1-(S-a)*Z))
QQ=s.expand(sum(s.Rational(720,factorial(j))*EE.coeff(Z,6-j)
                *s.prod(u+i for i in range(2,j)) for j in range(2,7)))
NUM=s.cancel(D*(1-a)**4*QQ.subs(u,-a/(1-a)))
assert s.expand(s.resultant(5*D*(a*a-S*a+T),NUM,a)
                +5*D*D*(15*x*x-20*x+6)*P2*P10)==0

def mult(A,B,K):
    C=[K(0)]*(len(A)+len(B)-1)
    for i,a in enumerate(A):
        for j,b in enumerate(B): C[i+j]=C[i+j]+a*b
    return C
def accum(A,B,k,K):
    while len(A)<len(B): A.append(K(0))
    for j,b in enumerate(B): A[j]=A[j]+k*b
def rate_poly(K,X,d):
    E=[K(1)]
    for a in (X,X,d): E=mult(E,[K(1),-a],K)
    E.append(K(0))
    Q=[K(0)]*5
    for j in range(2,7):
        v=[K(720)/factorial(j)*E[6-j]]
        for i in range(2,j):v=mult(v,[K(i),K(1)],K)
        accum(Q,v,K(1),K)
    return Q
def algebra(K,P):
    # A monic quotient; testing a unit means inverting multiplication by it.
    P=[t/P[-1] for t in P[:-1]]; n=len(P)
    class L:
        def __init__(self,a=0):self.a=([K.cv(a)]+[K(0)]*(n-1) if type(a)!=list else a)
        @staticmethod
        def cv(a):return a if type(a)==L else L(a)
        def __bool__(a):return any(a.a)
        def __add__(a,b):return L([i+j for i,j in zip(a.a,L.cv(b).a)])
        __radd__=__add__
        def __neg__(a):return L([-t for t in a.a])
        def __sub__(a,b):return a+-L.cv(b)
        def __rsub__(a,b):return L.cv(b)+-a
        def __mul__(a,b):
            C=mult(a.a,L.cv(b).a,K)
            for i in range(len(C)-1,n-1,-1):
                for j,t in enumerate(P):C[i-n+j]=C[i-n+j]-C[i]*t
            return L(C[:n])
        __rmul__=__mul__
        def inv(a):
            cols=[]
            for j in range(n):
                v=[K(0)]*n;v[j]=K(1);cols.append((a*L(v)).a)
            A=[list(v)+[K(int(j==0))] for j,v in enumerate(zip(*cols))]
            for j in range(n):
                i=next((i for i in range(j,n) if A[i][j]),None)
                assert i is not None
                A[j],A[i]=A[i],A[j]
                A[j]=[a/A[j][j] for a in A[j]]
                for i in range(n):
                    if i!=j:A[i]=[u-A[i][j]*v for u,v in zip(A[i],A[j])]
            r=L([row[-1] for row in A]);assert not (r*a-1)
            return r
        def __truediv__(a,b):return a*L.cv(b).inv()
        def __rtruediv__(a,b):return L.cv(b)*a.inv()
        def out(a):return [t.out() for t in a.a]
    return L,L([K(0),K(1)]+[K(0)]*(n-2))

def coeff(L,clocks,A,b,j):
    power=lambda c,k: c if k==1 else c*c
    c=[power(a,j) for a in clocks]; one=[L(1)]*6
    def mv(v):return [sum((A[i][h]*v[h] for h in range(i)),L(0)) for i in range(6)]
    Ac=mv(c); A1=mv(one)
    L1=mv(Ac); L2=mv([u*v for u,v in zip(c,A1)]); L3=mv(A1)
    return sum((m*(u+v+a*w) for m,u,v,a,w in zip(b,L1,L2,c,L3)),L(0))-L(1)/(2*(j+1))

for PP,p in [(P2,7),(P10,29)]:
    K=field(PP,p); X,S0,T0=nodes(K); E=quadratic(K,S0,T0)
    aa=E(0,1); dd=E(S0,-1)
    C=value(E,rate_poly(E,E(X),dd),-aa/(1-aa))
    aa=-C.a/C.b; dd=S0-aa
    assert not (aa*aa-S0*aa+T0)
    k=1-aa; Q=rate_poly(K,X,dd)
    h=[K(1)]
    for i in range(1,5):h.append(Q[i]/Q[0]-(k/aa)*h[i-1])
    assert not h[4]
    m,W=pair_data(X,dd,aa)
    Wx=W(1,1,2,3); U=W(3,1,2,3); V=W(3,2,2,3); R=W(2,1,2,3)
    f3=h[2]+h[3]
    for j in (2,3,4):
        if j==2:
            c=dd/(aa*(aa-dd)); gam=1/(720*k*dd)
            n0=R*c/Wx+X/(aa*(aa-X)); n1=-m[1]*c/Wx+c/(aa-X)
            L,G=algebra(K,[gam*n0,gam*n1-m[3]*(aa-X)*f3,U*c])
            H=L(1); J=(L(R)-L(m[1]-Wx)*G)/L(Wx)
            early=[dd,X,X]; b0=[m[2],m[1]-Wx,Wx]
        elif j==3:
            c=X/(aa*(aa-X)); gam=1/(720*k*X)
            h0=R/Wx;h1=-m[2]/Wx
            P=mult([-m[3]*f3,V*c/(aa-dd)],[K(0),h0,h1],K)
            t=mult([h0,h1],[dd/aa,c],K)
            t[0]=t[0]+c*(aa-dd)
            for i,v in enumerate(t):P[i]=P[i]+gam*v/((aa-X)*(aa-dd))
            L,G=algebra(K,P)
            H=L(h0)+L(h1)*G;J=L(1)
            early=[X,dd,X]; b0=[m[1]-Wx,m[2],Wx]
        else:
            L=K; G=L(1); H=1/(720*k*V*X); J=R/m[2]-H
            early=[X,X,dd]; b0=[m[1]-Wx,Wx,m[2]]
        cs=[L(c) if type(c)!=L else c for c in [K(0)]+early+[aa,K(0)]]
        b=[L(c) if type(c)!=L else c for c in [m[0]-1]+b0+[m[3],K(1)]]
        A=[[L(0) for _ in range(6)] for _ in range(6)]
        A[1][0]=cs[1];A[2][0]=cs[2]-G; A[2][1]=G
        A[3][0]=cs[3]-J-H;A[3][1]=J;A[3][2]=H
        poly=[]
        for i in range(4):
            Y=[L(1)]
            for j0 in range(i):accum(Y,poly[j0],A[i][j0],L)
            poly.append(mult([L(0),1/(cs[4]-cs[i])],Y,L))
        Y=mult([L(1),L(1)],[L(t) if type(t)!=L else t for t in h],L)
        Y[0]=L(0)
        for i in range(3,-1,-1):
            A[4][i]=Y[i+1]/poly[i][-1]
            accum(Y,poly[i],-A[4][i],L)
        assert not any(Y)
        first,last=[i for i,t in enumerate(early,1) if not(t-X)]
        def fill(r):
            rr=[L(1),L(0),L(0),L(0),L(0),L(-1)]
            rr[first],rr[last]=-r,r
            for i in range(5):
                A[5][i]=(1-cs[i])*b[i]+rr[i]-sum((A[t][i]*b[t] for t in range(i+1,5)),L(0))
        fill(L(0)); f=coeff(L,cs,A,b,1)
        fill(L(1)); g=coeff(L,cs,A,b,1)-f
        fill(-f/g); r=coeff(L,cs,A,b,2)
        r.inv()
        print(s.degree(PP,x),p,j,r.out())
