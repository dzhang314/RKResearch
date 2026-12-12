
from flint import fmpq_mpoly_ctx,fmpq
from math import comb
from itertools import combinations
C=fmpq_mpoly_ctx.get(('S','t','k','z'));S,t,k,z=C.gens();o=C.constant(0);one=C.constant(1)
def mul(*rows):
 A=[one]
 for B in rows:
  H=[o]*(len(A)+len(B)-1)
  for i,a in enumerate(A):
   for j,b in enumerate(B):H[i+j]+=a*b
  A=H
 return A
def dv(f,g):
 q,r=divmod(f,g);assert r==0;return q
def det(A):
 if len(A)==1:return A[0][0]
 return sum(((-1)**i*h*det([r[:i]+r[i+1:]for r in A[1:]])for i,h in enumerate(A[0])if h!=0),o)
def coef(f,j,k):
 return C.from_dict({tuple(0 if i==j else l for i,l in enumerate(a)):b for a,b in f.to_dict().items()if a[j]==k})
def pol(f):return sum((a*z**i for i,a in enumerate(f)),o)
d=[-1,20,-120,300,-330,132];D=lambda x:sum((a*x**i for i,a in enumerate(d)),o)
T=3*S*S-15*S+20
L=dv(16*D(S*t)-S**3*T*D(2*t),S-2)
R0=[o,-2*S*t*t,6*t,S-4];U0=mul([-t,one],[-2*t,one],[-S*t,one]);R=[a+k*b for a,b in zip(R0,U0)]
FR=mul([-2*t,one],[-S*t,one],R)
def rem(f):
 a=list(f)
 while len(a)>5:
  h=a.pop()/132
  j=len(a)-5
  for i in range(5):a[i+j]-=d[i]*h
 return a+[o]*(5-len(a))
P6=[one]+[C.constant(fmpq(42*d[i],i+1))for i in range(6)]
rho=rem(mul([o,one], [one,-one], P6))
M=[rem([o]*i+FR)for i in range(5)]
adj=[det(M[:i]+[rho]+M[i+1:])for i in range(5)]
assert all(v.degrees()[2]<=4 for v in adj)
assert all(a==b*det(M)for a,b in zip(rem(mul(FR,adj)),rho))
Q=adj[4];K=pol(adj[:4]);Kp=sum(((-1)**i*comb(j,i)*adj[j]*z**i for i in range(4)for j in range(i,4)),o)
# Actual first additional quiet living site in normalized units.
r0=pol([a+k*b for a,b in zip([o,-2*S,6*one,S-4],mul([-one,one],[-2*one,one],[-S,one]))])
Jd=r0*(z-2)*(z-S)+2*S*r0.compose(S,t,k,o)*D(t*z)
J=sum((coef(Jd,3,i)*z**(i+1)/(i+1)for i in range(6)),o)
J2=J.compose(S,t,k,2*one);JS=J.compose(S,t,k,S)
Hv=dv((S-2)*S**3*T*D(2*t)*J-D(t*z)*(S**3*T*(S-z)*J2+16*(z-2)*JS),z-2)
Jold=Hv.compose(S,t,k,S)
assert Jold%L==0
H=dv(Hv-Jold,z-S)
r=[sum(((-1)**j*comb(i,j)*R[i] for i in range(j,4)),o) for j in range(4)]
def pair(a,b,c,d0,d1,d2,d3):
 return (a**3*d0*d0+2*a*a*b*d1*d0+a*b*b*d1*d1+b*b*c*d2*d2+2*b*c*c*d2*d3
         +c**3*d3*d3+d1*d2*(a*b*c+b**3)+d1*d3*(a*c*c+b*b*c)
         +d2*d0*(a*a*c+a*b*b)+d3*d0*(3*a*b*c-b**3))
P=pair(3*z*z,-4*z,6*one,r[3],-r[2],r[1],-r[0])
def ds(f):
 return [(a.degrees() if sum(a.degrees())>14 else str(a),m)for a,m in f.factor()[1]]

H=dv(H,S**3*(S-2))
for i in range(8,3,-1):
 H-=S**(i-4)*dv(coef(H,0,i),coef(L,0,4))*L
assert H.degrees()==(3,9,1,4) and L.degrees()==(4,5,0,0)
from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
import time
prime=65537
U=fmpz_mod_poly_ctx(prime); x=U.gen()
def mc(a): return int(a.numerator)*pow(int(a.denominator),-1,prime)%prime
def collapse(poly):
 d=[[[[] for _ in range(poly.degrees()[0]+1)]for _ in range(poly.degrees()[2]+1)]for _ in range(poly.degrees()[3]+1)]
 for (i,j,k,l),v in poly.to_dict().items():
  while len(d[l][k][i])<=j:d[l][k][i].append(0)
  d[l][k][i][j]=mc(v)
 return [[[U(a)for a in k]for k in l]for l in d]
vQ,vK,vH,vL=map(collapse,(Q,K.compose(S,t,k,t*z),H,L))
def hom(f,g,m,n,F):
 mf=f.degree();ng=g.degree()
 if min(mf,ng)<0 or (mf<m and ng<n):return F(0)
 assert mf<=m and ng<=n
 a=F(1)
 if mf<m:a*=g.leading_coefficient()**(m-mf)*((-1)**((m-mf)*n))
 if ng<n:a*=f.leading_coefficient()**(n-ng)
 while g.degree()>0:
  i,j=f.degree(),g.degree()
  r=f%g
  h=r.degree()
  if h<0:return F(0)
  a*=g.leading_coefficient()**(i-h)*((-1)**(i*j))
  f,g=g,r
 return a*g[0]**f.degree()

def src(v,a):
 # work first over F_p[t], with a fixed numerical S
 def sp(r):
  q=U(0)
  for w in r[::-1]:q=q*a+w
  return q
 return [[sp(r)for r in row]for row in v]
def ev(ys,t,F):
 powers=[t**i for i in range(24)]
 return [[sum((F(int(v))*powers[i]for i,v in enumerate(r.coeffs())if int(v)!=0),F(0))for r in row]for row in ys]
weights=[pow(i+1,-1,prime) for i in range(20)]
def specialize(f,k,F,Z):
 return Z([sum((v*pow(k,i,prime)for i,v in enumerate(row)),F(0))for row in f])

def innert(tF,F,Z,zQ,zK,zH):
    kk=Z.gen()
    q=Z(ev(zQ,tF,F)[0])
    kz=ev(zK,tF,F);hz=ev(zH,tF,F)
    ys=[hom(specialize(kz,u,F,Z),specialize(hz,u,F,Z),3,4,F)for u in range(20)]
    zr=Z(0);b=Z(1)
    for i in range(20):
        zr+=ys[0]*b
        b=b*(kk-i)*weights[i]
        ys=[v-u for u,v in zip(ys,ys[1:])]
    return q,zr

def inn(a):
    l=src(vL,a)[0][0]
    assert l.degree()==5
    zQ,zK,zH=map(lambda v:src(v,a),(vQ,vK,vH))
    val=pow(int(l.leading_coefficient()),856,prime)
    for fi,m in l.factor()[1]:
        F=fq_default_ctx(modulus=fi,var='u',check_modulus=False)
        Z=fq_default_poly_ctx(F)
        tt=F.gen()
        q,zr=innert(tt,F,Z,zQ,zK,zH)
        nr=hom(q,zr,4,19,F).norm()
        val=val*pow(int(nr),m,prime)%prime
    return val

# Exact support certificates for the two pole weights, using the rescalings in the proof.
KT=K.compose(S,t,k,t*z)
assert Q.degrees()==(8,20,4,0) and KT.degrees()==(8,23,4,3)
assert H.degrees()==(3,9,1,4)
assert coef(L,1,5)==-10560*S**3*(S-4)
assert coef(L,1,0)==(S-2)**2*(3*S*S+3*S+2)
assert coef(L,1,4).compose(4*one,t,k,z)!=0
for i in range(1,5):
    assert all(5*a[0]>3*i for a in coef(L,1,i).to_dict())
assert coef(L,1,0).compose(o,t,k,z)==8

def support(f,a,s_w,t_w,k_w):
    g=f.compose(S+a,t,k,z)
    return [min(i*s_w+j*t_w+e*k_w for (i,j,e,l),v in g.to_dict().items()if l==h)
            for h in range(g.degrees()[3]+1)]
assert [support(f,0,5,-3,3)for f in (Q,KT,H)]==[[-24],[-24,-27,-30,-33],[-2,-7,-12,-15,-15]]
assert [support(f,4,1,-1,1)for f in (Q,KT,H)]==[[-16],[-16,-17,-18,-19],[-3,-4,-5,-6,-7]]
assert 3*856+(19*(-24)+4*(4*(-24)+3*(-6)-36)-228)==1284
assert 856+(19*(-16)+4*(4*(-16)+3*(-3)-12)-76)==136

# The shift/scaling k=4-S+t*xi exposes exact t factors. The top H coefficient loses one.
QQ,KK,HH=[f.compose(S,t,4-S+t*k,z)for f in (Q,K,H)]
assert all(a[1]>=4 for f in (QQ,KK)for a in f.to_dict())
assert all(a[1]>=1 for a in coef(HH,3,4).to_dict())
assert (12-9+16,19*4+4*19-76)==(19,76)
print('Exact first-quiet primitive, Cramer hull, and all three divisors: S^1284 (S-4)^136 L(S,0)^76.',flush=True)

Dcap=5*(19*8+4*(4*8+3*3))+4*(19*20+4*(4*23+3*9))
assert Dcap==5004
v=[inn(a)for a in range(5,5+Dcap+1)]
xs=[]
for _ in range(Dcap+1):
    xs.append(v[0])
    v=[(y-x)%prime for x,y in zip(v,v[1:])]
fp=U(0)
for i in range(Dcap,0,-1):
    fp=(fp+xs[i])*(x-(i+4))*pow(i,-1,prime)
fp+=xs[0]
assert fp.degree()==Dcap and fp(3)==inn(3)==41344
l0=(x-2)**2*(3*x*x+3*x+2)
cap=fp//(x**1284*(x-4)**136*l0**76)
assert cap.degree()==3280 and cap*(x**1284*(x-4)**136*l0**76)==fp
assert cap.gcd(x*(x-1)*(x-2)*(x-4)*l0).degree()==0
counts={}
for q,m in cap.factor()[1]:
    counts[m]=counts.get(m,0)+q.degree()
assert counts=={1:1080,4:180,60:20,140:2}
print('5005 exact values certify full degree 5004; guarded unit-led degree 3280 has 1282 distinct residue degrees.',flush=True)

a=4
l=src(vL,a)[0][0]
assert l.degree()==4
zQ,zK,zH=map(lambda v:src(v,a),(vQ,vK,vH))
count=0
for fi,m in l.factor()[1]:
    F=fq_default_ctx(modulus=fi,var='u',check_modulus=False)
    Z=fq_default_poly_ctx(F)
    q,zr=innert(F.gen(),F,Z,zQ,zK,zH)
    assert q.degree()==4 and zr.degree()==19 and q.gcd(zr).degree()==0
    count+=fi.degree()*m
assert count==4
print('S=4 excluded separately; every actual remaining S,t is integral at 65537 and both are units there.',flush=True)
