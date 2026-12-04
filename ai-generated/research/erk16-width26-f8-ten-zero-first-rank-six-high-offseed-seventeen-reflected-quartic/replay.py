# Exact reflected quartic projection and verification over the candidate fields.
import sympy as s
from flint import fmpq, fmpq_poly

T,X,a,y,u,v,w,r,t=s.symbols("T X a y u v w r t")
Q=T**4+u*T**3+v*T**2+w*T+r
J=s.expand(Q.subs(s.solve([s.integrate(T**k*Q,(T,0,1)) for k in (1,2,3)],(v,w,r))))
assert J==T**4+u*T**3-s.Rational(12,7)*u*T**2-s.Rational(15,7)*T**2+s.Rational(6,7)*u*T+s.Rational(10,7)*T-s.Rational(4,35)*u-s.Rational(3,14)
F=s.expand(J.subs(T,X/a)*a**4)
H=s.expand(J.subs({T:(1-X)/y,u:t})*y**4)
D=s.Poly(F-H,X)
assert D.nth(3)==a*u+t*y+4
C=[s.cancel(D.nth(i).subs(t,-(a*u+4)/y)) for i in (0,1,2)]
assert all(s.Poly(c,a,y,u,domain=s.QQ).degree(u)<=1 for c in C)
S0=[s.cancel(s.resultant(C[i],C[j],u)/a) for i,j in ((0,1),(0,2),(1,2))]
S0=[s.Poly(q,y,domain=s.QQ.poly_ring(a)) for q in S0]
P=[s.Poly(s.resultant(S0[i],S0[j],y),a,domain=s.QQ) for i,j in ((0,1),(0,2),(1,2))]
assert [z.degree() for z in P]==[22,16,12]
F6=s.Poly(480*a**6-1680*a**5-3220*a**4+16324*a**3-21168*a**2+11662*a-2401,a,domain=s.QQ)
assert F6.is_irreducible
assert P[0].gcd(P[1]).gcd(P[2]).monic()==s.Poly((a-1)**4*(10*a-7)*F6.as_expr(),a,domain=s.QQ).monic()
print("reflection projections [22,16,12]: gcd endpoint^4 times linear times irreducible sextic",flush=True)

A=fmpq_poly([0,1])
One=fmpq_poly([1])
Zero=fmpq_poly([])
def trim(L):
    while L and not L[-1]:L.pop()
    return L
def inv(x):
    g,u0,v0=x.xgcd(M)
    assert g==1
    return u0
def rem(B,C):
    D=B[:];uu=inv(C[-1])
    while len(D)>=len(C):
        j=len(D)-len(C);q=(D[-1]*uu)%M
        for i,x in enumerate(C):D[i+j]=(D[i+j]-q*x)%M
        trim(D)
    return D
def gc(B,C):
    while C:B,C=C,rem(B,C)
    if not B:return B
    t0=inv(B[-1]);return [(x*t0)%M for x in B]
def ycoeff(P):
    Q=s.Poly(s.expand(P),y,a,domain=s.QQ)
    R=[Zero]*(Q.degree(y)+1)
    for (j,i),c in Q.terms():
        R[j]=(R[j]+fmpq(str(c))*powers[i])%M
    return trim(R)
def at_y(P,Y):
    R=Zero
    for p in reversed(ycoeff(P)):R=(R*Y+p)%M
    return R

def check(P):
    global M,powers
    f=P.monic()
    M=fmpq_poly([fmpq(str(x)) for x in reversed(f.all_coeffs())])
    powers=[One]
    for _ in range(32):powers.append((powers[-1]*A)%M)
    R=[]
    for q in S0:R=gc(R,ycoeff(q.as_expr()))
    assert len(R)==2 and R[1]==1
    Y=-R[0]
    U=None
    for q in C:
        qq=s.Poly(q,u)
        S=at_y(qq.nth(1),Y)
        if S:
            U=(-at_y(qq.nth(0),Y)*inv(S))%M
            break
    assert U is not None
    if M.degree()==1:assert Y==fmpq(7,10) and U==-fmpq(20,7)
    FF=s.Poly(F,X,u,a,domain=s.QQ)
    Jco=[Zero]*5
    for (k,j,i),q in FF.terms():
        Jco[k]=(Jco[k]+fmpq(str(q))*powers[i]*U**j)%M
    AA=A%M; BB=(One-Y)%M
    Q=[Zero]*7
    for i,c in enumerate(Jco):
        for j,p in enumerate([AA*BB,-(AA+BB),One]):
            Q[i+j]=(Q[i+j]+c*p)%M
    L=[[sum(x/((k+i+j+2)*(k+i+j+3)) for k,x in enumerate(Q))%M
        for j in range(3)] for i in range(3)]
    p,q,r0=L
    det=sum(p[i]*(q[(i+1)%3]*r0[(i+2)%3]-q[(i+2)%3]*r0[(i+1)%3]) for i in range(3))%M
    assert det!=0
    print(f"degree-{M.degree()} candidate field: linear reflected scale, nonzero first 3-by-3 moment minor",flush=True)

check(s.Poly(10*a-7,a,domain=s.QQ))
check(F6)
