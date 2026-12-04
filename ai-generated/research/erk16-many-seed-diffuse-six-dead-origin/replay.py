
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
def J(n):
 num=Y**(n+1)*(Y-1)**n
 for _ in range(n): num=num.derivative(2)
 r,e=divmod(num,Y);assert not e
 return r/coefficient(r,n).to_dict()[(0,0,0)]
def det(A):
 out=const(0)
 for P in permutations(range(len(A))):
    sg=(-1)**sum(P[i]>P[j]for i in range(len(P))for j in range(i+1,len(P)))
    z=const(sg)
    for i,j in enumerate(P): z*=A[i][j]
    out+=z
 return out
def rup(div,k,n):
 W=J(n);m=div.degrees()[2]
 for j in range(n,m-1,-1):
    u=coefficient(W,j)
    W=k*W-u*Y**(j-m)*div
 assert W.degrees()[2]<m
 return [coefficient(W,j)for j in range(m)]

def run(k,m,degrees,rho):
    Q=k*(Y**3+B0*Y+C0)-m*(Y*Y+B*Y+C)
    H=Q*(Y-a)*(Y-(1-d))
    V=[rup(H,k,n)for n in range(6,10)]
    G=None
    got=[]
    for inds in combinations(range(5),4):
        D=det([[c[i]for c in V]for i in inds])
        P,tail=divmod(D,k**9)
        assert not tail
        R=P.resultant(E,"d")
        assert R and R.degrees()[1:]==(0,0)
        got.append(R.degrees()[0])
        G=R if G is None else G.gcd(R)
    assert got==degrees
    assert G==rho**5
    return rho
rho0=(72*a**5+567*a**4-4696*a**3+9240*a**2-7200*a+2000)/72
rho1=(27*a**4+54*a**3-207*a**2+180*a-50)/27
r0=run(L0,M0,[126,122,118,114,110],rho0)
r1=run(L1,M1,[121,117,113,109,105],rho1)
A=L0.resultant(M0,"d")
B=L1.resultant(M1,"d")
C=L0.resultant(L1,"d")
assert [q.degrees() for q in (A,B,C)]==[(5,0,0),(4,0,0),(3,0,0)]
assert r0.gcd(r1)==1 and A.gcd(r1)==1 and B.gcd(r0)==1
assert A.gcd(B).gcd(C)==1
print("Both exact coefficient charts and all three zero-leading-coefficient edge tests exclude six contrasts.")
