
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

Dhost=val(D,h)
assert not ((integral(J5)-F.fmpq(1,42)*val(J5,1))*F0-1)%Dhost
print("fixed Lobatto host factor identity verified exactly")
prime=491
Mctx=F.nmod_mpoly_ctx.get(["t","z","y","m"],prime)
def mod(P,h0):
 arr={}
 for (j,*k),v in P.to_dict().items():
   k=tuple(k)
   assert int(v.q)%prime
   arr[k]=(arr.get(k,0)+int(v.p)*pow(int(v.q),-1,prime)*pow(h0,j,prime))%prime
 return Mctx.from_dict(arr)
def uni(P):
 assert P.degrees()[1:]==(0,0,0)
 return F.nmod_poly([P.to_dict().get((i,0,0,0),0)for i in range(P.degrees()[0]+1)],prime)
hosts=[45,232,246,260,447]
assert sorted(int(v)for v,k in F.nmod_poly([-1,20,-120,300,-330,132],prime).roots()if k==1)==hosts
for h0 in hosts:
  e,g,w,e_drop,e_lead=map(lambda P:mod(P,h0),[E,GG,W,Ed,EE])
  R=g.resultant(w,'y')
  assert g.degrees()[2]==3 and w.degrees()[2]==12 and R.degrees()[1]==96 and e.degrees()[1]==3
  V=uni(e.resultant(R,'z'))
  assert V.degree()==708
  assert uni(e_lead).degree()==4 and e_drop.degrees()[1]==2
  Zlead=uni(Mctx.from_dict({(i,0,0,0):v for(i,j,k,o),v in e_drop.to_dict().items()if j==2}))
  Ylead=Mctx.from_dict({(i,j,0,0):v for(i,j,k,o),v in g.to_dict().items()if k==3})
  # The degree-drop case can use integral t, z and y rather than a t-degree bound.
  rs=[uni(e_lead).gcd(q0).degree() for q0 in [Zlead,uni(e_drop.resultant(Ylead,'z')),uni(e_drop.resultant(R,'z'))]]
  assert rs==[0,0,0]
  print(f"p491 host {h0}: finite t projection of residue degree 708; cubic leader-zero chart excluded")
CZ=F.fmpz_mpoly_ctx.get(["t","z","y","m"])
def center(P):
  T={}
  for (j,*k),v in P.to_dict().items():
    k=tuple(k);T[k]=T.get(k,F.fmpq(0))+v/F.fmpq(2**j)
  d=math.lcm(*(int(v.q)for v in T.values()))
  vals={k:int(v.p)*(d//int(v.q))for k,v in T.items()if v}
  c=math.gcd(*vals.values())
  return CZ.from_dict({k:v//c for k,v in vals.items()})
E0,G0,W1,Q0,C0=map(center,[E,GG,W,Qm,crs])
print("center branch exact core",W1.degrees(),Q0.degrees(),C0.degrees(),flush=True)
W2=Q0.resultant(C0,"m")
print("center W2",W2.degrees(),len(W2.to_dict()),flush=True)
v=[]
for i,Wj in enumerate([W1,W2],1):
    R=G0.resultant(Wj,"y")
    print("center R",i,R.degrees(),len(R.to_dict()),flush=True)
    V=E0.resultant(R,"z")
    print("center V",i,V.degrees(),len(V.to_dict()),flush=True)
    assert V.degrees()[1:]==(0,0,0)
    Pproj=F.fmpz_poly([V.to_dict().get((k,0,0,0),0)for k in range(V.degrees()[0]+1)])
    v.append(Pproj//Pproj.content())

def uni0(P):
 assert P.degrees()[1:]==(0,0,0)
 v0=F.fmpz_poly([P.to_dict().get((i,0,0,0),0)for i in range(P.degrees()[0]+1)])
 return v0//v0.content()
guards=[uni0(center(val(P,2*t))),uni0(E0.resultant(center(3*z*z-15*z+20),"z")),uni0(center(EE))]
print("center guard degrees",[a.degree()for a in guards],flush=True)
T0=v[0].gcd(v[1]);print("exact center gcd degree",T0.degree(),flush=True)
for a in guards:
  k=0
  while not T0%a:
    T0=T0//a;k+=1
  print("exact guard power",k,"residual degree",T0.degree(),flush=True)
assert T0.degree()==0
print("the entire central-host rank-four extrema chart is excluded by exact characteristic-zero gcd",flush=True)
