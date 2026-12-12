
from flint import fmpq_mpoly_ctx,fmpq
C=fmpq_mpoly_ctx.get(('t','a','b','x'));t,a,b,x=C.gens();o=C.constant(0);one=C.constant(1)
def D(y):return sum((z*y**i for i,z in enumerate([-1,20,-120,300,-330,132])),o)
def dv(f,g):
 q,r=divmod(f,g);assert r==0;return q
def cf(f,j,i):
 return C.from_dict({tuple(0 if k==j else n for k,n in enumerate(a)):c for a,c in f.to_dict().items()if a[j]==i})
def sh(f):
 return [(str(q)if sum(q.degrees())<=12 else (q.degrees(),len(q.to_dict())),m)for q,m in f.factor()[1]]
f=lambda y:y*y*(2-y)
T=lambda y:3*y*y-15*y+20
WH=lambda y:y*y*(y-1)*(3*y-7)/3
D2=D(2*t);k=-3*D2/4
L=lambda x:D(t)*(2-x)-D2*(x-1)/4
J=dv(D(t*x)-k*WH(x)-f(x)*L(x),(x-1)*(x-2))
j0,j1,j2,j3=[cf(J,3,i)for i in range(4)]
aa=(a-3)*(a-4)*b*b+(a*a+4*a-20)*b - 8*(a*a-3*a+1)
vd=(a-2)**2
vn=b*(a-b)*(3*a*b-8*a-8*b+20)
qn=-4*vd*(b-1)*(b-2)
hn=2*b*aa-2*(vn-vd*f(b)+2*vd*b*(b-1))
en=2*aa+(hn-qn)/2
ld=vn*(b-1)*(b-2)
ln=vd*(D(t*b)+k*b**3*T(b)/12)-vn*(L(b)+k*(14-3*b*b-3*b)/12)
A0=ld*(j0*aa*aa-j2*hn*aa-j3*en*hn)-ln*hn*(en-2*aa)
A1=ld*(j1*aa*aa+j2*en*aa+j3*(en*en-hn*aa))-ln*(2*en*aa-en*en+hn*aa)
B=dv(D(t*a)-D2*a**3*T(a)/16,a-2)

A=[]
for g0,den in ((A0,b*(b-1)*(b-2)),(A1,(b-1)*(b-2))):
 v=dv(g0,den)
 old=v.compose(t,a,a,x)
 assert old%B==0
 A.append(dv(v-old,b-a))
assert [v.degrees() for v in A]==[(5,10,5,0),(5,12,6,0)]
P=dv(A[0].resultant(A[1],'b'),a*a*(a-2)**14)
Y=B.resultant(P,'a')
F0=dv(dv(Y,Y.gcd(Y.derivative('t'))),t)
assert Y.degrees()==(518,0,0,0) and F0.degrees()==(209,0,0,0)
parts=F0.factor()[1]
assert all(m==1 for _,m in parts)
assert sorted(f.degrees()[0]for f,_ in parts)==[4,4,5,5,10,14,15,38,55,59]
print('Distinct mixed pair: exact virtual b=a removal, scale projection degree 518, guarded squarefree degree 209.',flush=True)

def evala(f,v):return f.compose(t,C.constant(v),b,x)
def evalb(f,v):return f.compose(t,a,C.constant(v),x)
oldb=[evalb(s,1) for u in A for s in (u,u.derivative('b'))]
# Clearing a degree-two polynomial for the two virtual clean labels.
product=(8*x-20)/3
rem=[[one,o],[o,one]]
for i in range(2,5):
 z0=rem[-1]
 rem.append([-product*z0[1],z0[0]+x*z0[1]])
Lclean=[sum((cf(B,1,i)*r[j]for i,r in enumerate(rem)),o)for j in (0,1)]
Nclean=Lclean[0].resultant(Lclean[1],'x')
Pguard=A[0].resultant(aa,'b')
Ng=B.resultant(Pguard,'a')

def pairprod(a,b,c,d0,d1,d2,d3):
 return (a**3*d0*d0+2*a*a*b*d1*d0+a*b*b*d1*d1+b*b*c*d2*d2+2*b*c*c*d2*d3
         +c**3*d3*d3+d1*d2*(a*b*c+b**3)+d1*d3*(a*c*c+b*b*c)
         +d2*d0*(a*a*c+a*b*b)+d3*d0*(3*a*b*c-b**3))

C0=fmpq_mpoly_ctx.get(('A','B','C','x','y','z'))
A0s,B0s,C0s,x0,y0,z0=C0.gens()
assert pairprod(A0s,B0s,C0s,C0.constant(1),x0+y0+z0,x0*y0+x0*z0+y0*z0,x0*y0*z0)==(
       (A0s+B0s*(x0+y0)+C0s*x0*y0)*(A0s+B0s*(x0+z0)+C0s*x0*z0)*(A0s+B0s*(y0+z0)+C0s*y0*z0))

from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
from itertools import combinations
from math import comb
prime=1609
assert all(prime%d!=0 for d in range(2,41))
Up=fmpz_mod_poly_ctx(prime)
def mr(v):return int(v.numerator)*pow(int(v.denominator),-1,prime)%prime
def uv(q):
 d=q.to_dict()
 return Up([mr(d.get((i,0,0,0),fmpq(0))) for i in range(q.degrees()[0]+1)])
def det(A,z):
 if len(A)==1:return A[0][0]
 return sum(((-1)**i*h*det([r[:i]+r[i+1:]for r in A[1:]],z)for i,h in enumerate(A[0])),z)
tmod=uv(F0)
assert tmod.degree()==209 and tmod.gcd(tmod.derivative()).degree()==0 and tmod(0)!=0

counts={}
for factor,_ in parts:
 deg=factor.degrees()[0]
 if deg==4:lab='old2' if evala(B,2)%factor==0 else 'a4'
 elif deg==5:lab='drop' if cf(B,1,4)%factor==0 else 'a3'
 else:lab=deg
 if lab in ('old2','a3','a4'):
  old={'old2':2,'a3':3,'a4':4}[lab]
  assert evala(B,old)%factor==0 and evala(P,old)%factor==0
  if lab!='old2':
   assert [evala(v,old).degrees()[2] for v in A]==[4,5]
 if lab=='drop':
  assert cf(B,1,4)%factor==0
  assert all(cf(P,1,j)%factor==0 for j in range(70,75))
 if lab==10:
  assert all(B.resultant(w,'a')%factor==0 for w in oldb)
 if lab==14:
  assert Nclean%factor==0
 if lab in (15,55):
  assert Ng%factor==0

 fp=uv(factor)
 assert fp.degree()==deg
 for fi,m in fp.factor()[1]:
  assert m==1
  if lab==14:
   F=fq_default_ctx(prime,2*fi.degree(),var='s')
   Z=fq_default_poly_ctx(F)
   ts0=Z([F(int(v)) for v in fi.coeffs()]).roots()
   assert len(ts0)==fi.degree() and all(m==1 for _,m in ts0)
   ts=ts0[0][0]
  else:
   F=fq_default_ctx(modulus=fi,var='s',check_modulus=False)
   Z=fq_default_poly_ctx(F);ts=F.gen()
  z=Z.gen()
  assert ts!=0 and Z([F(int(v))for v in fi.coeffs()])(ts)==0
  tp=[ts**i for i in range(70)]
  def at(poly,axis,a0=None,b0=None):
   arr=[F(0)for _ in range(poly.degrees()[axis]+1)]
   ap=None if a0 is None else [a0**i for i in range(poly.degrees()[1]+1)]
   bp=None if b0 is None else [b0**i for i in range(poly.degrees()[2]+1)]
   for k,v in poly.to_dict().items():
    arr[k[axis]]+=F(mr(v))*tp[k[0]]*(F(1)if ap is None else ap[k[1]])*(F(1)if bp is None else bp[k[2]])
   return Z(arr)
  ba,pa=at(B,1),at(P,1)
  ga=ba.gcd(pa)
  counts[lab]=counts.get(lab,0)+fi.degree()

  if lab=='drop':
   assert ba.degree()==3 and pa.degree()==69 and ga.degree()==0
   continue
  assert ba.degree()==4
  if lab==14:
   c0,c1=[at(w,3)for w in Lclean]
   assert c0.degree()==3 and c1.degree()==3
   gc=c0.gcd(c1)
   assert gc.degree()==1
   ss=-gc[0]/gc[1]
   quad=z*z-ss*z+(8*ss-20)/3
   assert ga.monic()==quad
   rr=quad.roots()
   assert len(rr)==2 and all(m==1 for _,m in rr)
   for i,(a0,_) in enumerate(rr):
    b0=rr[1-i][0]
    assert a0 not in (0,1,2) and b0 not in (0,1,2)
    ab0,ab1=[at(w,2,a0)for w in A]
    assert ab0.degree()==5 and ab1.degree()==6 and ab0.gcd(ab1).monic()==z-b0
   continue

  assert ga.degree()==1
  a0=-ga[0]/ga[1]
  if lab in ('old2','a3','a4'):
   assert a0==old
   if lab!='old2':
    b0,b1=[at(w,2,a0)for w in A]
    assert b0.degree()==4 and b1.degree()==5 and b0.gcd(b1).degree()==0
   continue

  assert a0 not in (0,1,2)
  if lab==10:
   assert ba.derivative()(a0)!=0
   assert all(ba.gcd(at(w,1)).monic()==ga.monic()for w in oldb)
   b0,b1=[at(w,2,a0)for w in A]
   assert b0.degree()==5 and b1.degree()==6 and b0.gcd(b1).monic()==(z-1)**2
   continue

  if lab in(15,55):
   assert ba.derivative()(a0)!=0 and ba.gcd(at(Pguard,1)).monic()==ga.monic()
  b01,b11=[at(w,2,a0)for w in A]
  gb=b01.gcd(b11)
  assert b01.degree()==5 and b11.degree()==6 and gb.degree()==1
  b0=-gb[0]/gb[1]
  if lab in(15,55):
   assert b01.derivative()(b0)!=0 and b01.gcd(at(aa,2,a0)).monic()==gb.monic()
   continue

  assert lab in(38,59) and b0 not in (0,1,2,a0)
  qd,hh,ee,q2=[at(w,2,a0,b0)[0]for w in(aa,hn,en,qn)]
  assert qd!=0 and q2!=0
  R=z*z*(2-z)*q2-4*(z-1)*(z*z*qd-ee*z+hh)
  assert R(a0)!=0
  rr=[R[i]*ts**(3-i)for i in range(4)]
  rh=[sum((F((-1)**j*comb(i,j))*rr[i]for i in range(j,4)),F(0))for j in range(4)]
  def prod(*rows):
   g=[Z(1)]
   for q in rows:
    H=[Z(0)]*(len(g)+len(q)-1)
    for i,u in enumerate(g):
     for j,v in enumerate(q):H[i+j]+=u*v
    g=H
   return g
  G=prod([Z(-2*ts),Z(1)],[Z(-a0*ts),Z(1)],[z-1,Z(1)],[Z(w)for w in rr])
  M=[[sum((v*(Z(42)/F(i+j+k+1)-1)for i,v in enumerate(G)),Z(0))-(G[0]if j+k==0 else Z(0))
       for k in range(3)]for j in range(4)]
  pair=pairprod(3*z*z,-4*z,Z(6),rh[3],-rh[2],rh[1],-rh[0])
  assert pair.degree()==6
  gp=pair
  for rows in combinations(M,3):gp=gp.gcd(det(rows,Z(0)))
  assert gp.degree()==0

assert counts=={'old2':4,'a4':4,'a3':5,'drop':5,10:10,14:14,15:15,55:55,38:38,59:59}
print('All exact exceptional blocks lifted; 97 ordinary scales have no actual late-pair or hull continuation.',flush=True)
