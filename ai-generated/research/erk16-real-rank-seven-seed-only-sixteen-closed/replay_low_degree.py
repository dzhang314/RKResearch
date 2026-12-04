import sympy as s
from flint import fmpq_mpoly_ctx, fmpq, fmpq_poly
x,t,aa,cc=s.symbols('x t a c')
S=fmpq_mpoly_ctx.get(("a","c"))
a,c=S.gens()
z=S.constant(0);o=S.constant(1)
J0=x**3-s.Rational(6,5)*aa**2*x+s.Rational(2,5)*aa**3
J1=aa*x*x-s.Rational(6,5)*aa**2*x+s.Rational(3,10)*aa**3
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

A,B=mom(J0,1),mom(J1,1)
C,D=mom(J0,2),mom(J1,2)
Phi=strip(A*D-C*B,[a,c,a-1,c-1])
assert Phi.degrees()==(4,4)
checks=[]
for name,R,T in (('first',A,B),('second',C,D)):
    L=[T*v-R*w for v,w in zip(coeff(J0,3),coeff(J1,3))]
    P=mont(L,mont([-a,o],[c-1,o]))
    M=[[sum(v/fmpq((i+j+k+2)*(i+j+k+3)) for k,v in enumerate(P))
        for j in range(4)] for i in range(5)]
    G=None
    Ns=[]
    for ids in combinations(range(5),4):
        N=strip(det([M[j] for j in ids]),[a,c,a-1,c-1,T])
        Ns.append(N)
        Rs=Phi.resultant(N,1)
        G=Rs if G is None else G.gcd(Rs)
        assert N.degrees()==(20,16) and Rs.degrees()==((104 if name=='first' else 100),0)
    expected=(72*a**5+567*a**4-4696*a**3+9240*a*a-7200*a+2000
              if name=='first' else 27*a**4+54*a**3-207*a*a+180*a-50)
    assert G.degrees()==((20 if name=='first' else 16),0)
    assert not G%expected**4 and not expected**4%G
    factors=expected.factor()[1]
    assert len(factors)==1 and factors[0][1]==1
    checks.append((name,T,Ns,expected))
d0=None
for f,g in ((A,B),(A,C),(A,D),(B,C),(B,D),(C,D)):
    d=f.resultant(g,1)
    d0=d if d0 is None else d0.gcd(d)
assert d0.degrees()==(0,0)
print('degree 3: simultaneous zero coefficients impossible',flush=True)

Xa=fmpq_poly([0,1]); one=fmpq_poly([1]); zero=fmpq_poly()
def coefficient(F0):
    t=[0]*(F0.degrees()[0]+1)
    for (i,j),q in F0.terms():
        assert j==0
        t[i]=q
    return fmpq_poly(t)
def cpoly(P):
    L=[zero]*(P.degrees()[1]+1)
    for (i,j),q in P.terms():L[j]=(L[j]+q*Xa**i)%f
    return trim(L)
def trim(A):
    while A and not A[-1]:A.pop()
    return A
def inv(P):
    g,u,v=P.xgcd(f)
    assert g==1
    return u
def gcd(A,B):
    while B:
        A=A[:]
        ic=inv(B[-1])
        while len(A)>=len(B):
            n=len(A)-len(B)
            z=A[-1]*ic%f
            for j,b in enumerate(B):A[n+j]=(A[n+j]-z*b)%f
            trim(A)
        A,B=B,A
    if not A:return A
    ic=inv(A[-1])
    return [x*ic%f for x in A]

for name,T,Ns,Q in checks:
    f=coefficient(Q)
    U=cpoly(Phi)
    for N in Ns:U=gcd(U,cpoly(N))
    V=gcd(U,cpoly(T))
    assert len(U)==2 and U==V
    print('degree 3:',name,'projection degrees',104 if name=='first' else 100,
          'field',f.degree(),'; the sole projected c is a zero denominator',flush=True)

# Common degree-two branch: the left/right weighted quadratic is transported
# only by the swap of its two roots, so a=5/6, beta=1/6 and J=x²-x+5/24.
P=fmpq_poly([fmpq(5,24),-1,1])*fmpq_poly([-fmpq(5,6),1])*fmpq_poly([-fmpq(1,6),1])
M=[[sum(v/fmpq((i+j+k+2)*(i+j+k+3)) for k,v in enumerate(P.coeffs()))
    for j in range(4)]for i in range(4)]
from flint import fmpq_mat
ans=fmpq_mat(M).det()
assert ans==fmpq(153479,92318805869202128240640000)
print('degree 2: fixed 4-by-4 moment determinant',ans,flush=True)
