
from itertools import permutations,combinations
from flint import fmpq, fmpq_mpoly_ctx
F=fmpq_mpoly_ctx.get(("a","d","Y"))
a,d,Y=F.gens()
B=-6*a/5; B0=-6*a*a/5
C=3*a*a/10;C0=2*a**3/5
L0=-d*d/4+(2+B)*d/3-(1+B+C)/2
M0=d**3/5-3*d*d/4+(3+B0)*d/3-(1+B0+C0)/2
L1=-d*d/5+(2+B)*d/4-(1+B+C)/3
M1=d**3/6-3*d*d/5+(3+B0)*d/4-(1+B0+C0)/3
E,er=divmod(L0*M1-L1*M0,d)
assert not er
def const(n): return F.constant(n)
def coefficient(p,i):
 return F.from_dict({(I,J,0):v for (I,J,k),v in p.to_dict().items()if k==i})
def det(A):
 out=const(0)
 for P in permutations(range(len(A))):
    sg=(-1)**sum(P[i]>P[j]for i in range(len(P))for j in range(i+1,len(P)))
    z=const(sg)
    for i,j in enumerate(P): z*=A[i][j]
    out+=z
 return out


def at(P,v):
    return P.compose(a,d,v)
def divi(P,d):
    q,r=divmod(P,d)
    assert not r
    return q
def intg(P):
    return F.from_dict({(I,J,k+1):v/(k+1) for (I,J,k),v in P.to_dict().items()})
def jacobi(n):
    Z=Y**(n+1)*(Y-1)**n
    for _ in range(n): Z=Z.derivative(2)
    P=divi(Z,Y)
    P=P/coefficient(P,n).to_dict()[(0,0,0)]
    assert all(not at(intg(P*Y**(j+1)),const(1)) for j in range(n))
    return P
def urup(X,div,k):
    n=X.degrees()[2];m=div.degrees()[2]
    W=X
    for j in range(n,m-1,-1):
        u=coefficient(W,j)
        W=k*W-u*Y**(j-m)*div
    assert not W or W.degrees()[2]<m
    return W

def divind(P,k,j):
    return divi(P,k**j)

def cofactor_polynomial(V, excluded, k, exponent):
    values=[]
    for j in range(5):
        D=(-1)**j*det([[col[i] for h,col in enumerate(V) if h!=j]
                       for i in range(len(V[0])) if i!=excluded])
        values.append(divind(D,k,exponent))
    return sum((v*base for v,base in zip(values,Bs)),const(0))


def certify(k,m,rho,degs5,degs6):
    global Bs
    Q=k*(Y**3+B0*Y+C0)-m*(Y*Y+B*Y+C)
    H=Q*(Y-a)*(Y-1+d)
    P=divi(intg(Y*(Y-a)*Q),Y**2*(Y-a)**2)
    Bs=[jacobi(n)for n in range(6,9)]
    V=[[coefficient(urup(Z,H,k),j)for j in range(5)]for Z in Bs]
    G=None; ds=[]
    for I in combinations(range(5),3):
        D=divind(det([[col[i]for col in V]for i in I]),k,5)
        R=E.resultant(D,"d")
        assert R and R.degrees()[1:]==(0,0)
        ds.append(R.degrees()[0]); G=R if G is None else G.gcd(R)
    assert tuple(ds)==degs5 and G==rho**4
    print("Five clocks:",ds,"monic gcd degree",G.degrees()[0],flush=True)
    Bs=[jacobi(n)for n in range(5,10)]
    V=[[coefficient(urup(B,H,k),j)for j in range(5)]for B in Bs]
    D=divind(det([[col[i]for col in V]for i in range(5)]),k,10)
    RR=[E.resultant(D,"d")]
    for i in range(5):
        S=cofactor_polynomial(V,i,k,6)
        rb=urup(S,P,k/6).resultant(P,"Y")
        RR.append(E.resultant(divmod(rb,E)[1],"d"))
    G=RR[0]
    for p in RR[1:]: G=G.gcd(p)
    ds=[p.degrees()[0]for p in RR]
    assert tuple(ds)==degs6 and G==rho**5
    print("Six clocks:",ds,"monic gcd degree",G.degrees()[0],flush=True)

rho0=(72*a**5+567*a**4-4696*a**3+9240*a**2-7200*a+2000)/72
rho1=(27*a**4+54*a**3-207*a**2+180*a-50)/27
certify(L0,M0,rho0,(96,92,88,88,84,80,84,80,76,72),(130,398,406,414,422,430))
certify(L1,M1,rho1,(92,88,84,84,80,76,80,76,72,68),(125,365,373,381,389,397))
z0=L0.resultant(M0,"d");z1=L1.resultant(M1,"d");z01=L0.resultant(L1,"d")
assert rho0.gcd(rho1)==1 and z0.gcd(rho1)==1 and z1.gcd(rho0)==1
assert z0.gcd(z1).gcd(z01)==1
from sympy import Matrix, Rational as q, integrate, prod, symbols
x=symbols("x")
R=prod(x-b for b in (q(1,6),q(3,8),q(5,8),q(5,6)))
P=x*x-x+q(5,24)
for k,goal in [(2,q(756551,269684519731200)),(3,q(-597887,3436970475371102208000))]:
    A=Matrix(k,k,lambda i,j: integrate(x**(i+j+1)*R*P,(x,0,1)))
    assert A.det()==goal
print("Both small rational quadratic hull determinants and all cubic chart guards are nonzero.")
