
from itertools import combinations
from flint import fmpq_mpoly_ctx,fmpq
C=fmpq_mpoly_ctx.get(('S','t','p','k'))
S,t,p,k=C.gens();o=C.constant(0);one=C.constant(1)
def mul(*polys):
 G=[one]
 for A in polys:
  H=[o]*(len(G)+len(A)-1)
  for i,g in enumerate(G):
   for j,a in enumerate(A):H[i+j]+=g*a
  G=H
 return G
def det(A):
 if len(A)==1:return A[0][0]
 return sum(((-1)**i*h*det([r[:i]+r[i+1:]for r in A[1:]])for i,h in enumerate(A[0])),o)
def ds(f):
 return [(a.degrees() if sum(a.degrees())>14 else str(a),m)for a,m in f.factor()[1]]
def dv(f,g):
 q,r=divmod(f,g);assert r==0;return q
D=lambda a:sum((b*a**i for i,b in enumerate([-1,20,-120,300,-330,132])),o)
T=3*S*S-15*S+20
L=dv(16*D(S*t)-S**3*T*D(2*t),S-2)
R0=[o,-2*S*t*t,6*t,S-4];U0=mul([-t,one],[-2*t,one],[-S*t,one]);Rh=[a+k*b for a,b in zip(R0,U0)]
G=mul([-2*t,one],[-S*t,one],[p-1,one])
G=mul(G,Rh)
M=[[sum((fmpq(42,i+j+n+1)*g-g for i,g in enumerate(G)),o)-(G[0]if j+n==0 else o)for n in range(3)]for j in range(4)]
E=[det(list(a))for a in combinations(M,3)]

def coef(f,j,k):
 return C.from_dict({tuple(0 if i==j else l for i,l in enumerate(a)):b for a,b in f.to_dict().items()if a[j]==k})
Ec=[[coef(a,3,j)for j in range(4)]for a in E]

A=dv(det(Ec),t**6)
assert A.degrees()==(24,48,12,0)
from math import comb

def pair(a,b,c,d0,d1,d2,d3):
    return (a**3*d0*d0+2*a*a*b*d1*d0+a*b*b*d1*d1+b*b*c*d2*d2+2*b*c*c*d2*d3
            +c**3*d3*d3+d1*d2*(a*b*c+b**3)+d1*d3*(a*c*c+b*b*c)
            +d2*d0*(a*a*c+a*b*b)+d3*d0*(3*a*b*c-b**3))

C0=fmpq_mpoly_ctx.get(('A','B','C','x','y','z'))
a,b,c,x,y,z=C0.gens()
assert pair(a,b,c,C0.constant(1),x+y+z,x*y+x*z+y*z,x*y*z)==(
       (a+b*(x+y)+c*x*y)*(a+b*(x+z)+c*x*z)*(a+b*(y+z)+c*y*z))
r=[sum(((-1)**j*comb(i,j)*Rh[i] for i in range(j,4)),o) for j in range(4)]
Pair=pair(3*p*p,-4*p,C.constant(6),r[3],-r[2],r[1],-r[0])
assert Pair.degrees()==(2,6,6,2)
B=dv(E[0].resultant(Pair,'k'),t**6)
assert B.degrees()==(18,36,24,0) and L.degrees()==(4,5,0,0)
assert L.compose(C.constant(4),t,p,k).degrees()==(0,4,0,0)
assert coef(L,1,5)==-10560*S**3*(S-4)
degree_pair_S=24*24+12*18
degree_pair_t=24*48+12*36
assert (degree_pair_S,degree_pair_t,5*degree_pair_S+4*degree_pair_t)==(792,1584,10296)
print('Exact two reflected-clock polynomials and formal outer scale degree cap 10296.',flush=True)

from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
prime=1609
assert all(prime%q!=0 for q in range(2,41))
U=fmpz_mod_poly_ctx(prime)
def mod(c):
    return int(c.numerator)*pow(int(c.denominator),-1,prime)%prime
lt=L.compose(C.constant(3),t,p,k).to_dict()
lt=U([mod(lt.get((0,i,0,0),fmpq(0))) for i in range(6)])
assert lt.degree()==5 and lt.gcd(lt.derivative()).degree()==0
factors=lt.factor()[1]
assert sorted(f.degree() for f,_ in factors)==[2,3]
for f,m in factors:
    assert m==1
    F=fq_default_ctx(modulus=f,var='u',check_modulus=False)
    Z=fq_default_poly_ctx(F)
    tt=F.gen()
    assert Z([F(int(q)) for q in f.coeffs()])(tt)==0
    def at(P):
        terms=P.compose(C.constant(3),t,p,k).to_dict()
        vv=[F(0) for _ in range(P.degrees()[2]+1)]
        for (i,j,l,r),c in terms.items():
            assert i==r==0
            vv[l]+=F(mod(c))*tt**j
        return Z(vv)
    aa,bb=at(A),at(B)
    assert aa.degree()==12 and bb.degree()==24 and aa.gcd(bb).degree()==0
print('Scale S=3: the two full-degree reflected-clock resultants are coprime in each marker factor field at 1609.',flush=True)
