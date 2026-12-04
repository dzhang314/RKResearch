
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
def beta(n):
    W=Y*(Y-1)
    P=W**(n+1)
    for _ in range(n): P=P.derivative(2)
    P=divi(P,W)
    P=P/coefficient(P,n).to_dict()[(0,0,0)]
    assert all(not (at(intg(P*Y*(1-Y)*Y**j),const(1))-at(intg(P*Y*(1-Y)*Y**j),const(0)))
               for j in range(n))
    return P
Bs=[beta(n) for n in range(5,10)]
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

def certify(k,m,rho,seed_degrees,contrast_degrees):
    Q=k*(Y**3+B0*Y+C0)-m*(Y*Y+B*Y+C)
    assert coefficient(Q,3)==k
    q1=at(Q,const(1))
    P=divi(intg(Y*(Y-a)*Q),Y**2*(Y-a)**2)
    assert coefficient(P,2)==k/6

    qquo,err=divmod(Q,Y-1)
    assert err==q1
    H=qquo*(Y-a)*(Y-1+d)
    V=[[coefficient(urup(B,H,k),j)for j in range(4)]for B in Bs]
    S=cofactor_polynomial(V,-1,k,9)
    rb=urup(S,P,k/6).resultant(P,"Y")
    R=[E.resultant(q1,"d"),E.resultant(rb,"d"),q1.resultant(rb,"d")]
    assert all(p and p.degrees()[1:]==(0,0) for p in R)
    ds=[p.degrees()[0] for p in R]
    if seed_degrees is not None: assert ds==seed_degrees
    assert R[0].gcd(R[1]).gcd(R[2])==rho
    print("Seed origin:", ds, "projected gcd degree",rho.degrees()[0],flush=True)

    H=Q*(Y-a)*(Y-1+d)
    V=[[coefficient(urup(B,H,k),j)for j in range(5)]for B in Bs]
    D=divind(det([[col[i]for col in V]for i in range(5)]),k,10)
    RR=[E.resultant(D,"d")]
    for i in range(5):
        S=cofactor_polynomial(V,i,k,6)
        rb=urup(S,P,k/6).resultant(P,"Y")
        rb=divmod(rb,E)[1]
        RR.append(E.resultant(rb,"d"))
    assert all(p and p.degrees()[1:]==(0,0) for p in RR)
    ds=[p.degrees()[0] for p in RR]
    assert ds==contrast_degrees
    G=RR[0]
    for p in RR[1:]: G=G.gcd(p)
    assert G==rho**5
    print("Contrast origin:", ds, "projected gcd degree",G.degrees()[0],flush=True)

rho0=(72*a**5+567*a**4-4696*a**3+9240*a**2-7200*a+2000)/72
rho1=(27*a**4+54*a**3-207*a**2+180*a-50)/27
certify(L0,M0,rho0,[18,442,520],[130,398,406,414,422,430])
certify(L1,M1,rho1,[17,407,485],[125,365,373,381,389,397])
z0=L0.resultant(M0,"d")
z1=L1.resultant(M1,"d")
z01=L0.resultant(L1,"d")
assert [z.degrees() for z in (z0,z1,z01)]==[(5,0,0),(4,0,0),(3,0,0)]
assert rho0.gcd(rho1)==1 and z0.gcd(rho1)==1 and z1.gcd(rho0)==1
assert z0.gcd(z1).gcd(z01)==1
print("All zero-leading-coefficient edge gcds are 1.")
