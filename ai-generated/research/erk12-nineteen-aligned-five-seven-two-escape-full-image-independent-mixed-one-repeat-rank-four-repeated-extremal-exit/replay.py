from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO
import sys, runpy, math, itertools, flint
base=Path(__file__).resolve().parent.parent
prefix="erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-"
sys.path.insert(0,str(base/(prefix+"zero-pool-both-repeat-no-cross-exit")))
from gates import aslist, m2u, irred_check, Df

with redirect_stdout(StringIO()):
    checks=runpy.run_path(str(base/(prefix+"one-repeat-rank-three-complete-exit")/"replay.py"))
M=checks["M"]
source=checks["d"]
assert (source["pr"],source["T"],source["Z"],source["Lam"])==(29,17,5,28)
d0=source["R0"]; assert d0==[14,25,24,23,9]

# Both extremal pairs. Actual membership in the opposite fresh hyperplane
# gives rho polynomially in u, because its leading derivative pivot is a unit.
p=29; C=flint.nmod_mpoly_ctx.get(['u','l'],p);u,l=C.gens();I=C.constant
inv=lambda n:pow(n,-1,p)
rho=1+sum(d0[j]*(j+1)*(2*u)**j for j in range(1,5))*inv(d0[0])
T=[[38,2,0,0,0],[-360,-3,3,0,0],[1200,0,-4,4,0],[-1650,0,0,-5,5],[792,0,0,0,-6]]
Dstar=[(j+2)*d for j,d in enumerate(d0)]
B0d=[sum(T[i][j]*d0[j]for j in range(5))+Dstar[i]for i in range(5)]
X=[2*l**(j-1)*inv(j+1)for j in range(1,6)]
Y=[sum((l**(j-k)*k*(2*u)**(k-1)for k in range(2,j+1)),I(0))*inv(j+1)for j in range(1,6)]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
rows=[(dot(X,V),dot(Y,V))for V in (d0,B0d,Dstar)]
cross=[]
for i,j in itertools.combinations(range(3),2):
    a,b=rows[i];c,d=rows[j]
    D,r=divmod(a*d-b*c,u)
    assert not r and D.degrees()==(3,3)
    cross.append(D)
ps=[m2u(cross[i].resultant(cross[j],'l'),p,0,{1:0})for i,j in itertools.combinations(range(3),2)]
assert [Q.degree()for Q in ps]==[18,18,18]
x=flint.nmod_poly([0,1],p)
q=x*x+x+24
assert ps[0].gcd(ps[1]).gcd(ps[2])==(x-10)**2*q**2
irred_check(q,p)
print("both extremal: cross resultants degree18 with unit leaders; u=10 or one irreducible quadratic orbit")
def spec(P,fc,U):
    a=[fc(0)for _ in range(P.degrees()[1]+1)]
    for(i,j),v in P.to_dict().items():a[j]+=fc(int(v))*U**i
    return flint.fq_default_poly_ctx(fc)(a)
fresh=[sum(int(v)*u**i*rho**j*l**k for(i,j,k),v in P.to_dict().items())for P in M]
for fc,U in [(flint.fq_default_ctx(p=p,degree=1),10),
             (flint.fq_default_ctx(modulus=flint.fmpz_mod_poly_ctx(p)(aslist(q))),None)]:
    U=fc(U) if U is not None else fc.gen()
    ms=[spec(P,fc,U)for P in fresh+cross]
    assert [v.degree()for v in ms]==[4,5,4,3,3,3]
    h=ms[0]
    for r in ms[1:]:h=h.gcd(r)
    assert h.degree()==0
print("both fresh residue orbits: all full-degree original prefix and cross polynomials have joint gcd one")

# Shifted fresh pair and actual harmonic singleton. Fixed-root Cauchy rank.
CX=flint.nmod_mpoly_ctx.get(['u','X'],p);u,X=CX.gens()
t,z,lam=source["T"],source["Z"],source["Lam"]
W=(X-2*t)*(X-t*z)*(X-(1-2*u))**2*(X-lam)*(1-X)**2
D=Df(X)
K=42*X*X*(1-X)**2*D.derivative('X')
assert D.degrees()[1]==5
columns=[F%D for F in (W,X*W,K)]
def colcoef(P,j):
    return CX.from_dict({(i,0):int(v)for(i,k),v in P.to_dict().items()if k==j})
A=[[colcoef(Q,j)for Q in columns]for j in range(5)]
def det(M):
    return sum((-1)**sum(f[i]>f[j]for i in range(3)for j in range(i+1,3))
               *math.prod(M[i][j]for i,j in enumerate(f))for f in itertools.permutations(range(3)))
minors=[m2u(det([A[i]for i in ids]),p,0,{1:0})for ids in itertools.combinations(range(5),3)]
assert [m.degree()for m in minors]==[4]*10
h=minors[0]
for m in minors[1:]:h=h.gcd(m)
assert h.degree()==0
print("shifted fresh pair: ten original Cauchy rank minors attain quartic u cap and have joint gcd one")
print("mixed L10 one-repeat with an extremal repeated-end pair: impossible in both rank-four placements")
