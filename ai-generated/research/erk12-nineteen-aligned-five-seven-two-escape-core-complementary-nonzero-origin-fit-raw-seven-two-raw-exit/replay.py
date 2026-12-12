
from math import comb
from flint import fmpq_mpoly_ctx,fmpq
C=fmpq_mpoly_ctx.get(('t','z','p'));t,z,p=C.gens();o=C.constant(0);one=C.constant(1)
def prod(*fs):
 a=[one]
 for b in fs:
  d=[o]*(len(a)+len(b)-1)
  for i,x in enumerate(a):
   for j,y in enumerate(b):d[i+j]+=x*y
  a=d
 return a
def det(A):
 if len(A)==1:return A[0][0]
 return sum(((-1)**i*h*det([r[:i]+r[i+1:]for r in A[1:]])for i,h in enumerate(A[0])if h!=0),o)
def divexact(a,b):
 q,r=divmod(a,b);assert r==0;return q
def fs(a):
 return [(str(q) if sum(q.degrees())<=18 else (q.degrees(),len(q.to_dict())),m)for q,m in a.factor()[1]]
D0=[-1,20,-120,300,-330,132]
D=lambda x:sum((a*x**i for i,a in enumerate(D0)),o)
B=[q*t**j for j,q in enumerate(D0)]
D2=D(2*t)
for i,k in ((3,20),(4,-15),(5,3)):B[i]-=D2*k/16
Cs=[o]*5;Cs[-1]=B[5]
for i in (3,2,1,0):Cs[i]=B[i+1]+2*Cs[i+1]
assert B[0]+2*Cs[0]==0
a4=Cs[4]
Q=z*o
for j,a in enumerate(Cs):Q+=a*z**j
rp=[o]*4;rp[3]=Cs[4]
for i in (2,1,0):rp[i]=Cs[i+1]+z*rp[i+1]
assert Cs[0]+z*rp[0]==Q
def pair(a,b,c,d0,d1,d2,d3):
 return (a**3*d0*d0+2*a*a*b*d1*d0+a*b*b*d1*d1+b*b*c*d2*d2+2*b*c*c*d2*d3
      +c**3*d3*d3+d1*d2*(a*b*c+b**3)+d1*d3*(a*c*c+b*b*c)
      +d2*d0*(a*a*c+a*b*b)+d3*d0*(3*a*b*c-b**3))

C0=fmpq_mpoly_ctx.get(('A','B','C','x','y','z'))
a,b,c,x,y,z0=C0.gens()
assert pair(a,b,c,C0.constant(1),x+y+z0,x*y+x*z0+y*z0,x*y*z0)==(
      (a+b*(x+y)+c*x*y)*(a+b*(x+z0)+c*x*z0)*(a+b*(y+z0)+c*y*z0))

def gates(rp):
 R=[r*t**(3-i)for i,r in enumerate(rp)]
 G=prod([-2*t,one],[p-1,one],R)
 M=[[sum((fmpq(42,i+j+k+1)*g-g for i,g in enumerate(G)),o)-(G[0]if j+k==0 else o)
     for k in range(4)]for j in range(4)]
 E=det(M)
 r=[sum(((-1)**j*comb(i,j)*R[i]for i in range(j,4)),o)for j in range(4)]
 a,b,c=3*p*p,-4*p,C.constant(6)
 d0,d1,d2,d3=r[3],-r[2],r[1],-r[0]
 P=pair(a,b,c,d0,d1,d2,d3)
 return E,P

U=sum(((2**j+4)*a for j,a in enumerate(rp)),o)
V=sum(((2**j+4)*a for j,a in enumerate(Cs[:4])),o)
assert a4.gcd(V)==one
J=U.resultant(Q,'z')

H=divexact(J,a4**4)
assert J.degrees()==(35,0,0) and H.degrees()==(15,0,0)
E,P=gates(rp)
from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx

assert Q.degrees()==(5,4,0) and U.degrees()==(5,3,0)
assert E.degrees()==(36,12,4) and P.degrees()==(16,6,6)
print('Exact cubic degree-drop exclusion and quartic ratio projection degree 35, guarded degree 15.',flush=True)

prime=1609
assert all(prime%q!=0 for q in range(2,41))
U0=fmpz_mod_poly_ctx(prime)
def mr(a):
 return int(a.numerator)*pow(int(a.denominator),-1,prime)%prime
d=H.to_dict()
h=U0([mr(d.get((i,0,0),fmpq(0))) for i in range(16)])
assert h.degree()==15 and h.gcd(h.derivative()).degree()==0 and h(0)!=0
factors=h.factor()[1]
assert sorted(f.degree() for f,_ in factors)==[1,1,13]
for f,m in factors:
 assert m==1
 F=fq_default_ctx(modulus=f,var='u',check_modulus=False)
 Z=fq_default_poly_ctx(F)
 tt=F.gen()
 assert tt!=0 and Z([F(int(a)) for a in f.coeffs()])(tt)==0
 def at(q,j,zz=None):
  ans=[F(0) for _ in range(q.degrees()[j]+1)]
  tp=[tt**i for i in range(q.degrees()[0]+1)]
  zp=None if zz is None else [zz**i for i in range(q.degrees()[1]+1)]
  for a,b in q.to_dict().items():
   ans[a[j]]+=F(mr(b))*tp[a[0]]*(F(1) if zp is None else zp[a[1]])
  return Z(ans)
 q0,u0=at(Q,1),at(U,1)
 assert q0.degree()==4 and u0.degree()==3
 g=q0.gcd(u0)
 assert g.degree()==1
 zz=-g[0]/g[1]
 e,b=at(E,2,zz),at(P,2,zz)
 assert e.degree()==4 and b.degree()==6 and e.gcd(b).degree()==0
print('All 15 residue scales at 1609 recover the omitted label and fail the original ordinary/pair conditions.',flush=True)
