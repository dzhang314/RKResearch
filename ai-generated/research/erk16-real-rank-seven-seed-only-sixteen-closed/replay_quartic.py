import sympy as s
from flint import fmpq_mpoly_ctx, fmpz_mod_mpoly_ctx, fmpz, fmpq_poly, fmpq
x,t,aa,cc=s.symbols('x t a c')
S=fmpq_mpoly_ctx.get(("a","c"))
a,c=S.gens()
z=S.constant(0);o=S.constant(1)
J0=x**4-s.Rational(8,7)*aa**3*x+s.Rational(3,7)*aa**4
J1=aa*x**3-s.Rational(6,5)*aa**3*x+s.Rational(2,5)*aa**4
J2=aa*aa*x*x-s.Rational(6,5)*aa**3*x+s.Rational(3,10)*aa**4
def conv(P):
    out=z
    for (i,j),v in s.Poly(P,aa,cc,domain=s.QQ).terms():out+=fmpq(int(v.p),int(v.q))*a**i*c**j
    return out
def coeff(P,d):return [conv(s.Poly(P,x).nth(i)) for i in range(d+1)]
def mom(P,j):
    return conv(sum(v/(i[0]+j+1) for i,v in s.Poly(P.subs(x,1-cc*t),t).terms()))
def mont(P,Q):
    Z=[z for i in range(len(P)+len(Q)-1)]
    for i,v in enumerate(P):
        for j,w in enumerate(Q):Z[i+j]+=v*w
    return Z
from itertools import combinations
def det(M):
    B=[row[:] for row in M]
    n=len(B);last=o;sign=1
    for k in range(n-1):
        i=next((i for i in range(k,n) if B[i][k]),None)
        if i is None:return z
        if i!=k:B[i],B[k]=B[k],B[i];sign=-sign
        p=B[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                y=p*B[i][j]-B[i][k]*B[k][j]
                assert y%last==0
                B[i][j]=y//last
            B[i][k]=z
        last=p
    return sign*B[-1][-1]
def strip(F,ds):
    for D in ds:
        while F and F%D==0:F=F//D
    return F


A,B,C=mom(J0,1),mom(J1,1),mom(J2,1)
D,E,F=mom(J0,2),mom(J1,2),mom(J2,2)
Delta=B*F-C*E
U=C*D-A*F
V=A*E-B*D
L=[Delta*v+U*w+V*t0 for v,w,t0 in zip(coeff(J0,4),coeff(J1,4),coeff(J2,4))]
P=mont(L,mont([-a,o],[c-1,o]))
M=[[sum(v/fmpq((i+j+k+2)*(i+j+k+3)) for k,v in enumerate(P))
    for j in range(4)] for i in range(5)]
Ns=[]
for rows in combinations(range(5),4):
    d=det([M[j] for j in rows])
    e=a**12*c**4
    assert d%e==0
    N=d//e
    assert N.degrees()==(28,28)
    Ns.append(N)

# Exact second left stop and actual cofactor, without taking any projected
# leading-coefficient division. The numerator satisfies the primary stops identically.
S3=fmpq_mpoly_ctx.get(('a','c','z'))
a3,c3,x3=S3.gens()
def t3(P0):
    out=S3.constant(0)
    for (i,j),v in P0.terms():out+=v*a3**i*c3**j
    return out
def t2(P0):
    out=z
    for (i,j,k),v in P0.terms():
        assert k==0
        out+=v*a**i*c**j
    return out
L3=mont([z,-a,o],L)
I=sum(t3(v)*fmpq(1,k+1)*x3**(k+1) for k,v in enumerate(L3))
mask=x3**2*(x3-a3)**2
assert I%mask==0
Bp=I//mask
assert Bp.degrees()[2]==3
Scof=[(-1)**j*det([[M[i][k] for k in range(4) if k!=j] for i in range(3)])
      for j in range(4)]
Cp=sum(t3(v)*x3**j for j,v in enumerate(Scof))
assert Cp.degrees()[2]==3
Sb=t2(Cp.resultant(Bp,2))
assert Sb.degrees()==(114,93)
print('moment minors bidegree (28,28); paid second-stop resultant (114,93)',flush=True)

# One exact characteristic-zero projection fixes the leading-degree guard.
first=Ns[0].resultant(Ns[1],1)
assert first.degrees()==(1120,0)
print('exact first projection degree 1120',flush=True)

F6=fmpq_poly([-625,3250,-6300,4840,-160,-1440,432])
assert len(F6.factor()[1])==1 and F6.factor()[1][0][1]==1
Q6=sum(x*a**i for i,x in enumerate(F6.coeffs()))
nuis=(a-1)**64*((8*a-5)*Q6)**16
p=10007
assert fmpz(p).is_prime()
C0=fmpz_mod_mpoly_ctx.get(('a','c'),p)
a0,c0=C0.gens()
def red(P0):
    out=C0.constant(0)
    for (i,j),v in P0.terms():out+=int(v.p)*pow(int(v.q),-1,p)*a0**i*c0**j
    assert out.degrees()==P0.degrees()
    return out
R=[red(N) for N in Ns]
G=R[0].resultant(R[1],1)
assert G==red(first)
for q0 in R[2:]+[red(Sb)]:
    G=G.gcd(R[0].resultant(q0,1))
N0=red(nuis)
assert G.degrees()==(176,0) and not N0%G and not G%N0
print('residue projection gcd (a-1)^64 ((8a-5)F6)^16',flush=True)

# Exact local denominator-zero candidates and basepoint orders.
deps=[strip(P0,[a,c,a-1,c-1]) for P0 in (Delta,U,V)]
pr=[deps[i].resultant(deps[j],1) for i,j in ((0,1),(0,2),(1,2))]
assert [r.degrees()[0] for r in pr]==[12,16,22]
G=pr[0].gcd(pr[1]).gcd(pr[2])
G0=(a-1)**4*(8*a-5)*Q6
assert not G%G0 and not G0%G
for T in [Delta,U,V]:
    assert min(sum(k) for k,v in T.compose(a+1,c+1).terms())>=2
for N in Ns:
    assert min(sum(k) for k,v in N.compose(a+1,c+1).terms())>=8
N=Ns[0].subs({0:1})
assert N.degrees()==(0,28) and not N%(c-1)**8 and N%(c-1)**9
print('local a=c=1: multiplicity 8 and exact order bounds',flush=True)

Xa=fmpq_poly([0,1]); one=fmpq_poly([1]); zero=fmpq_poly()
def cpoly(P0):
    L0=[zero]*(P0.degrees()[1]+1)
    for (i,j),v in P0.terms():L0[j]=(L0[j]+v*Xa**i)%f
    return trim(L0)
def trim(L0):
    while L0 and not L0[-1]:L0.pop()
    return L0
def inv(q0):
    g,k,h=q0.xgcd(f)
    assert g==1
    return k
def gcd(A0,B0):
    while B0:
        A0=A0[:]
        ic=inv(B0[-1])
        while len(A0)>=len(B0):
            n=len(A0)-len(B0)
            z0=A0[-1]*ic%f
            for j,b0 in enumerate(B0):A0[n+j]=(A0[n+j]-z0*b0)%f
            trim(A0)
        A0,B0=B0,A0
    if not A0:return A0
    ic=inv(A0[-1])
    return [x0*ic%f for x0 in A0]
def qmul(A0,B0):
    out=[zero]*(len(A0)+len(B0)-1)
    for i,v in enumerate(A0):
        for j,w in enumerate(B0):out[i+j]=(out[i+j]+v*w)%f
    return trim(out)
def qadd(A0,B0):
    out=[zero]*max(len(A0),len(B0))
    for i,v in enumerate(A0):out[i]=v
    for i,v in enumerate(B0):out[i]=(out[i]+v)%f
    return trim(out)
def peval(P0,cc):
    out=zero
    for v in reversed(P0):out=(out*cc+v)%f
    return out
from itertools import permutations
def d4(M0):
    out=[]
    for js in permutations(range(4)):
        v=[one]
        for i,j in enumerate(js):v=qmul(v,M0[i][j])
        if sum(js[i]>js[j] for i in range(4) for j in range(i+1,4))%2:v=[-p0 for p0 in v]
        out=qadd(out,v)
    return out
for f in (fmpq_poly([-5,8]),F6):
    assert f(0)!=0 and f(1)!=0
    common=gcd(gcd(cpoly(Delta),cpoly(U)),cpoly(V))
    assert len(common)==3 and not common[0]
    ca=-common[1]
    assert ca and ca!=one
    n0=cpoly(Ns[0])
    assert len(n0)==29
    t=0
    while not peval(n0,ca):
        t+=1
        n0=[i*v for i,v in enumerate(n0) if i]
    assert t==4
    E0=cpoly(Ns[0])
    for N in Ns[1:]:E0=gcd(E0,cpoly(N))
    B0=[one]
    for _ in range(4):B0=qmul(B0,[-ca,one])
    assert E0==B0
    print('local field degree',f.degree(),': multiplicity 4; all projected c roots are forbidden',flush=True)

    # The actual singular branch: solve one nonzero coefficient, retaining free parameter.
    A0,B0,C0=[peval(cpoly(Q),ca) for Q in (A,B,C)]
    if not (B0 or C0):A0,B0,C0=[peval(cpoly(Q),ca) for Q in (D,E,F)]
    assert B0 or C0
    J0a=[peval(cpoly(Q),ca) for Q in coeff(J0,4)]
    J1a=[peval(cpoly(Q),ca) for Q in coeff(J1,4)]
    J2a=[peval(cpoly(Q),ca) for Q in coeff(J2,4)]
    if C0:
        ic=inv(C0)
        R0=[(j0-A0*ic*j2)%f for j0,j2 in zip(J0a,J2a)]
        R1=[(j1-B0*ic*j2)%f for j1,j2 in zip(J1a,J2a)]
    else:
        ic=inv(B0)
        R0=[(j0-A0*ic*j1)%f for j0,j1 in zip(J0a,J1a)]
        R1=J2a
    beta=(one-ca)%f
    P0=qmul(R0,qmul([-Xa%f,one],[-beta,one]))
    P1=qmul(R1,qmul([-Xa%f,one],[-beta,one]))
    W=[
        [[sum(v/((k+i+j+2)*(k+i+j+3)) for k,v in enumerate(P))%f for P in (P0,P1)]
         for j in range(4)]
        for i in range(5)
    ]
    G=None
    for rows in combinations(range(5),4):
        q0=d4([W[i] for i in rows])
        G=q0 if G is None else gcd(G,q0)
    assert G==[one]
    print('actual singular field degree',f.degree(),': pencil minor gcd 1',flush=True)
