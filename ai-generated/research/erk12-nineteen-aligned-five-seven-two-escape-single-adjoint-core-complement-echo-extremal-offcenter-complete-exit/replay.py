
import flint as F,itertools,math
C=F.fmpq_mpoly_ctx.get(["h","t","z","y","m"])
h,t,z,y,m=C.gens()
Z=C.constant(0)
I=C.constant(1)
def cv(V):
  return [C.constant(int(v))if isinstance(v,int) else v for v in V]
def trim(L):
  while L and not L[-1]:L=L[:-1]
  return L
def add(A,B):
  return trim([(A[i]if i<len(A)else Z)+(B[i]if i<len(B)else Z)for i in range(max(len(A),len(B)))])
def mul(A,B):
  Q=[Z]*(len(A)+len(B)-1)
  for i,a in enumerate(A):
   for j,b in enumerate(B): Q[i+j]+=a*b
  return trim(Q)
def sc(A,c):return trim([a*c for a in A])
def val(A,x):
 o=Z
 for k in A[::-1]:o=o*x+k
 return o
def quo(A,a):
  B=[Z]*(len(A)-1);b=Z
  for i in range(len(A)-1,0,-1):
   b=b*a+A[i];B[i-1]=b
  return trim(B)
def J(A):return [Z]+[val*F.fmpq(1,j+1) for j,val in enumerate(A)]
def integral(A):return sum(val*F.fmpq(1,j+1) for j,val in enumerate(A))
def der(A):return [x*j for j,x in enumerate(A)if j>0]
D= cv([-1,20,-120,300,-330,132])
P=quo(D,h)
invP=F.fmpq(1,132)
def rem(A):
 A=list(A)
 while len(A)>4:
  k=A[-1]*invP
  i=len(A)-5
  for j in range(5):A[i+j]-=k*P[j]
  A.pop()
 return trim(A)
def lin(a):return [-a,I]
p=2*t;r=t*z;L=t*y
P3=mul(mul(cv([0,1]),lin(p)),lin(r))
J5=mul(cv([0,1]),P)
Qp,Qr=quo(P,p),quo(P,r)
B=rem(sc(mul(mul(quo(P,0),Qp),Qr),-1))

s=mul(mul(cv([1,-1]),cv([1,-1])),mul(lin(h),lin(h)))
M=[integral([Z]*i+mul(s,P3))for i in range(5)]
n=[M[j+1]-L*M[j]for j in range(4)]
c0=n[1]*n[3]-n[2]**2;c1=n[1]*n[2]-n[0]*n[3];c2=n[0]*n[2]-n[1]**2
Q=[c0,c1,c2];Qm=val(Q,m);Cc=mul(lin(L),Q)
q=1-h
psi=mul(cv([1,-1]),add(add([q*q],sc(lin(h),-q)),sc(mul(lin(h),lin(I)),-2)))
S=integral(mul(mul(psi,P3),Cc))
F0=val(der(D),h)*(42*h*(1-h)**2)
Rcal=lambda A:rem(mul(B,J(A)))
IP=val(Rcal(P3),L);If=val(Rcal(mul(P3,lin(t))),L)
RG=Rcal(J5);IG=val(RG,L)
K=If-(L-t)*IP
ctl=F0*IG*S-(t-m)*K*(c2*(h+m)+c1)*(q**3)
crs=IG*val(Rcal(mul(mul(P3,lin(L)),lin(m))),m)-(t-m)*K*val(RG,m)

UU=-K*(t-h)*q**3
VV=F0*IG*S-K*(t*(c2*h+c1)+c0)*q**3
W=VV**2-c1*VV*UU+c0*c2*UU**2

def cf(P,var,k):
 return C.from_dict({tuple(0 if i==var else j for i,j in enumerate(a)):v for a,v in P.to_dict().items()if a[var]==k})
E,rr=divmod(16*val(J5,t*z)-z**3*(3*z*z-15*z+20)*val(J5,2*t),t*z*(z-2));assert not rr
AA=2*y**3-3*y**2*z-9*y*y+15*y*z+10*y-20*z
BB=2*y*z-5*y-3*z*z+11*z-10
P0,rr=divmod(y**3*AA*(3*z*z-15*z+20)*val(J5,2*t)-16*z*BB*val(J5,t*y),t*y);assert not rr
P0,rr=divmod(P0,y-2);assert not rr
P0=P0-(z**3-6*z**2+10*z)*E
GG=val(quo([cf(P0,3,j)for j in range(5)],z),y)
assert GG*(y-z)==P0
EE=cf(E,2,3)
Ed=E-EE*z**3
assert [u.degrees()[1:]for u in [E,GG,W,Ed,EE]]==[(4,3,0,0),(4,5,3,0),(36,12,12,0),(4,2,0,0),(4,0,0,0)]
print("exact formal E,G0,clock-eliminant t,z,y degrees: (4,3,0), (4,5,3), (36,12,12)",flush=True)

Rctx=F.fmpq_mpoly_ctx.get(["t","z","y","m","h"])
tt,zz,yy,mm,hh=Rctx.gens()
QH=66*hh**4-132*hh**3+84*hh*hh-18*hh+1
def red(a): return a%QH
def move(P):
 return red(Rctx.from_dict({(i,j,k,o,h0):v for (h0,i,j,k,o),v in P.to_dict().items()}))
def getcoeffs(P,j,deg=None):
 d=P.degrees()[j] if deg is None else deg
 items=[{} for _ in range(d+1)]
 for k,v in P.to_dict().items():
  items[k[j]][tuple(0 if i==j else b for i,b in enumerate(k))]=v
 return list(map(Rctx.from_dict,items))
def prod(*args):
 r=Rctx.constant(1)
 for a in args:r=red(r*a)
 return r
def cube_quad(a,b,c,d,e,f,g):
 return red(prod(a,a,g,g,g)-prod(a,b,f,g,g)-2*prod(a,c,e,g,g)+prod(a,c,f,f,g)
    +3*prod(a,d,e,f,g)-prod(a,d,f,f,f)+prod(b,b,e,g,g)-prod(b,c,e,f,g)
    -2*prod(b,d,e,e,g)+prod(b,d,e,f,f)+prod(c,c,e,e,g)-prod(c,d,e,e,f)+prod(d,d,e,e,e))

def rb(P,d0,d1):
 return Rctx.from_dict({(d0-k[0],d1-k[1],k[2],k[3],k[4]):v for k,v in P.to_dict().items()})
def box(P,d0,d1,tot=None):
 return red(Rctx.from_dict({k:v for k,v in P.to_dict().items()if k[0]<=d0 and k[1]<=d1
              and (tot is None or k[0]+k[1]<tot)}))
def powbox(P,k,d0,d1):
 r=Rctx.constant(1)
 while k:
  if k%2:r=box(r*P,d0,d1)
  k//=2
  if k:P=box(P*P,d0,d1)
 return r
def divfast(P,A,k):
 if not k:return P
 d0,d1=P.degrees()[:2]
 a0,a1=A.degrees()[:2]
 b0,b1=d0-k*a0,d1-k*a1
 assert min(b0,b1)>=0
 Rv=rb(A,a0,a1)
 ct=Rv.to_dict().get((0,0,0,0,0))
 assert ct and all(not (m0[0]==m0[1]==0 and m0[4]>0) for m0 in Rv.to_dict())
 iv=Rctx.constant(1/ct)
 n=1
 while n<b0+b1+1:
  n*=2
  iv=box(iv*(2-box(Rv*iv,b0,b1,n)),b0,b1,n)
 ip=powbox(iv,k,b0,b1)
 qr=rb(box(box(rb(P,d0,d1),b0,b1)*ip,b0,b1),b0,b1)
 assert not red(P-prod(qr,red(A**k))),("reversed-box exact division removed", k)
 return qr
def creduce(A,B,idx):
 cs=getcoeffs(A,idx)
 a=cs[3]
 ps=getcoeffs(B,idx)
 m=len(ps)-1
 for i in range(m,2,-1):
  p0=ps[i]
  for j in range(i-3):
   ps[j]=red(a*ps[j])
  for j in range(3):
   ps[i-3+j]=red(a*ps[i-3+j]-p0*cs[j])
 qr=cube_quad(a,cs[2],cs[1],cs[0],ps[2],ps[1],ps[0])
 k=2*m-4
 # Exact cancellation in Q(h)[remaining variables], since divisors have
 # rational coefficient on their largest t,(z) monomial.
 qr=divfast(qr,a,k)
 return qr
Ee0,Gg0,Ww0=map(move,[E,GG,W])
R1=creduce(Gg0,Ww0,2)
assert R1.degrees()[:4]==(156,96,0,0)
print("quartic coefficient field: exact first inner resultant bidegree (156,96)")
V1=creduce(Ee0,R1,1)
assert V1.degrees()[:4]==(708,0,0,0)
Vexact=V1
print("quartic coefficient field: exact first outer projection degree 708")
guards=[move(val(P,2*t)),move(EE)]
# Res_z(E,q) is a polynomial in t; q is fixed quadratic with leader 3.
cs=getcoeffs(Ee0,1)
guards.append(cube_quad(cs[3],cs[2],cs[1],cs[0],Rctx.constant(3),Rctx.constant(-15),Rctx.constant(20)))
for G0,e0 in zip(guards,[48,36,6]):
 V1=divfast(V1,G0,e0)
 print(f"earned exact guard power {e0}, remaining degree {V1.degrees()[0]}")
assert V1.degrees()[:4]==(324,0,0,0)

# Good place of the degree-four compositum: h=232 mod 491.
prime=491
assert (66*232**4-132*232**3+84*232**2-18*232+1)%prime==0
assert (264*232**3-396*232**2+168*232-18)%prime!=0
Mctx=F.nmod_mpoly_ctx.get(["t","z","y","m"],prime)
def mod0(P,field=False):
 arr={}
 for key,v0 in P.to_dict().items():
  k,h0=(key[:4],key[4])if field else (key[1:],key[0])
  assert int(v0.q)%prime
  u0=int(v0.p)*pow(int(v0.q),-1,prime)*pow(232,h0,prime)
  arr[k]=(arr.get(k,0)+u0)%prime
 return Mctx.from_dict(arr)
def uni(P):
 assert P.degrees()[1:]==(0,0,0)
 return F.nmod_poly([P.to_dict().get((i,0,0,0),0)for i in range(P.degrees()[0]+1)],prime)
assert Qm.degrees()[1:]==(6,2,2,2) and crs.degrees()[1:]==(18,7,4,4)
e,g,w,qq,cs=map(mod0,[E,GG,W,Qm,crs])
assert e.degrees()[1]==g.degrees()[2]==3 and w.degrees()[2]==12
assert qq.degrees()[3]==2 and cs.degrees()[3]==4
Rmod=g.resultant(w,"y")
assert Rmod==mod0(R1,field=True)
assert e.resultant(Rmod,"z")==mod0(Vexact,field=True)
W2=qq.resultant(cs,"m")
assert W2.degrees()==(60,22,16,0)
R2=g.resultant(W2,"y")
assert R2.degrees()==(244,146,0,0)
P2=uni(e.resultant(R2,"z"))
P1res=uni(mod0(V1,field=True))
assert P1res.degree()==324 and P2.degree()==1088 and P1res.gcd(P2).degree()==0
print("p491 h232: exact first projection matches direct reduction; degrees 324 and 1088 coprime")
print("complete off-center extrema exclusion; beta-zero complementary echo is impossible")
