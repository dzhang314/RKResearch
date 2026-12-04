
from itertools import combinations
from flint import fmpq, fmpq_mpoly_ctx
R=fmpq_mpoly_ctx.get(("a","z","u"));a,z,u=R.gens();Z,O=R.constant(0),R.constant(1)
def r(i,j):return fmpq(i,j)
L={2:(3*z-2)/12,3:(4*z**2+3*z-4)/20,4:(5*z**3+4*z**2+3*z-6)/30,5:(6*z**4+5*z**3+4*z**2+3*z-8)/42}
S={2:a**3/12,3:a**2*(2*a+1)/20,4:a*(3*a**2+2*a+1)/30,5:(4*a**3+3*a**2+2*a+1)/42}

for j in range(2,6):
    T=[Z]*(j+1)
    T[0]=R.constant(r(2*j-2,(j+1)*(j+2)))
    T[1]=R.constant(-r(6*j,(j+1)*(j+2)))
    T[j]=O
    assert sum((T[k]/(k+1) for k in range(j+1)),Z)==0
    assert sum((T[k]/(k+2) for k in range(j+1)),Z)==0
    assert sum((T[k]*(z**(k+2)/(k+2)-z**(k+1)/(k+1)) for k in range(j+1)),Z)==z*(z-1)**2*L[j]
    assert sum((T[k]*a**(5-k)/((k+1)*(k+2)) for k in range(j+1)),Z)==(a-1)**2*S[j]

E={j:L[j]*S[2]-L[2]*S[j] for j in (3,4,5)}
D=a*z*(4*z-3)-3*z+2
assert E[3]==a**2*D/240
def polys(U):
    P=[Z]*6
    for j,Q in U.items():
        P[j]+=Q
        P[1]-=r(6*j,(j+1)*(j+2))*Q
        P[0]+=r(2*j-2,(j+1)*(j+2))*Q
    return P
def mat(P):
    F=[Z]*8
    for k,x in enumerate(P):
        F[k]+=z*x
        F[k+1]-=(1+z)*x
        F[k+2]+=x
    F=[a**(7-k)*x for k,x in enumerate(F)]
    def f(i):return sum((x/((i+k+2)*(i+k+3)) for k,x in enumerate(F)),Z)
    def split(x):
        T=[Z,Z]
        for (i,j,k),c in x.terms():
            assert k<=1
            T[k]+=c*a**i*z**j
        return T
    return [split(f(i+1))+[-x for x in split(f(i))] for i in range(6)]
def det(A):
    n=len(A);B=[r[:] for r in A];last=O;sign=1
    for k in range(n-1):
        i=next((i for i in range(k,n) if B[i][k]),None)
        if i is None:return Z
        if i!=k:B[i],B[k]=B[k],B[i];sign=-sign
        p=B[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                t=p*B[i][j]-B[i][k]*B[k][j]
                assert t%last==0
                B[i][j]=t//last
            B[i][k]=Z
        last=p
    return sign*B[-1][-1]
V=-(E[5]+u*E[4])
W=S[2]*E[3]
P=polys({5:W,4:W*u,3:S[2]*V,2:-(E[3]*(S[5]+u*S[4])+V*S[3])})
M=mat(P)
def reduce(P):
    for x in (a,a-1,z,z-1,a*z-1,D):
        while P and P%x==0:
            P//=x
    return P
minor=[(I,reduce(det([M[i] for i in I]))) for I in combinations(range(6),4)]
minor=[(I,P) for I,P in minor if P]
assert len(minor)==15 and all(P.degrees()==(22,12,0) for _,P in minor)
print("generic maximal minors",len(minor),"bidegree",minor[0][1].degrees()[:2],flush=True)
I_ref,P_ref=minor[0]
G=Z
num=0
for I,F in minor[1:]:
    E=P_ref.resultant(F,"z")
    assert E and E.degrees()==(424,0,0)
    G=G.gcd(E)
    num+=1
assert num==14 and G==a**104*(a-1)**8
print("generic projected minors",num,"degree",424,"gcd a^104*(a-1)^8",flush=True)
