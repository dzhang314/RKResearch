# Nonzero-leader raw pair: other fixed clock exclusion on all ordered distinct host pairs.
from pathlib import Path
from runpy import run_path
from contextlib import redirect_stdout
from io import StringIO
inp=Path(__file__).resolve().parent.parent / "erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-shared-marker-clean-seven-raw-nine-double-conic-exit" / "replay.py"
with redirect_stdout(StringIO()):
 raw0=run_path(str(inp))
clean_test=raw0['try_clean']
data0=raw0['data']
globals().update({n:v for n,v in data0.items() if not n.startswith('__')})

rg=(r-s1)*(r-s2)*(r-S)
zg=(z-s1)*(z-s2)*(z-S)
lg1=(z-s2)*(z-S)/(S-1)
lg2=(z-s1)*(z-S)/(2-S)
lgS=(z-s1)*(z-s2)/((S-1)*(S-2))
kS=(S**3*T/8+fmpq(3,2)*W[3])/V[3]
f0=Rat(-F1,(S0-2)*Hx)
Vn=lambda x:f0*x*x*(x*Rat(D0p)-Rat(N0p))
Vz=Vn(z);Vr=Vn(r)
Wz=Wa(z,Vz);Wr=Wa(r,Vr)
PQ=[]
for j in range(1,5):
 b=lambda x:r**(4-j)*(x**j-r**j)
 for mode in (0,1):
  fac=lambda x:x if mode==0 else -r
  raw2=lg1*fac(s1)*b(s1)-fmpq(1,2)*lg2*fac(s2)*b(s2)+lgS*fac(S)*kS*b(s2)
  mz=fac(z)*(z*b(z)+fmpq(3,2)*b(s2)*Wz)/Vz
  mr=fac(r)*fmpq(3,2)*b(s2)*Wr/Vr
  m=(rg*(mz-raw2)-zg*(mr-raw2.at(r)))/(z-r)
  assert not (m.d%(z0-r0)==0)
  PQ.append(m)
ld=C.constant(1)
for v in PQ:ld=(ld//ld.gcd(v.d))*v.d
cp=[v.n*(ld//v.d)for v in PQ];g=cp[0]
for c in cp[1:]:g=g.gcd(c)
cc=[c//g for c in cp]

d0x=3*S0**3-15*S0*S0+24*S0-4;n0x=6*S0**3-26*S0*S0+36*S0
support=S0*(S0-1)*(S0-2)*T0*r0*(r0-1)*(r0-2)*(r0-S0)*z0*(z0-1)*(z0-2)*(z0-S0)*(z0-r0)*(r0*d0x-n0x)*(z0*d0x-n0x)*F1*Hx
def guarded(a):
 while True:
  d=a.gcd(support)
  if d.degrees()==(0,0,0,0):return a.degrees()==(0,0,0,0)
  a=a//d
assert guarded(ld) and guarded(g)
zz0=-B1-r0*B2
def dzfact(f):
 k=f.degrees()[0]
 v=sum((co(f,0,i)*zz0**i*B2**(k-i)for i in range(k+1)),C.constant(0))
 while v!=0 and v.degrees()[1]>=2:
  m=v.degrees()[1]
  v=B2*v-co(v,1,m)*r0**(m-2)*Pdouble
 return v
assert all(dzfact(f)==0 for f in (F1,Hx,F2,*cc))
def ex(f):return [(list(map(int,ij[:3])),str(c))for ij,c in f.to_dict().items()]
data={'M':list(map(ex,cc)),'F2':ex(F2),'H':ex(Hx),'F1':ex(F1),'Phi':ex(Pdouble)}
print('other-fixed raw marker reduced with exactly guarded factors; all double-conic witnesses verified',flush=True)
from flint import fmpz_mpoly_ctx,fmpq_mpoly_ctx,fmpq_mat,fmpq
from itertools import permutations
from math import gcd,lcm,prod,isqrt
CZ=fmpz_mpoly_ctx.get(('beta','alpha','z','r','S'))
b,a,z,r,S=CZ.gens();one=CZ.constant(1);nil=CZ.constant(0)
EA=a**4-990*a*a+179685
T=3*S*S-15*S+20
assert 179685%15==0 and all(isqrt(u)**2!=u for u in (990**2-4*179685,179685,179685//15))
D5=[-1,20,-120,300,-330,132]
den=lcm(*(int(fmpq(q).denominator)for row in (data['F2'],*data['M']) for ij,q in row))
def v(a):return CZ.from_dict({(0,0,*ij):int(fmpq(q)*den)for ij,q in a})
def prim(q):
 g=gcd(*(int(v)for v in q.to_dict().values()));assert g%1697!=0
 return q//g
F2=prim(v(data['F2']))
Phi=prim(v([(list(map(int,ij[:3])),str(c))for ij,c in data0['Pdouble'].to_dict().items()]))
raw=[v(q)for q in data['M']]
dr=r*(3*S**3-15*S*S+24*S-4)-(6*S**3-26*S*S+36*S)
cuts=r*r*(r-2)*(r-S)*S**3*(S-1)*(S-2)**5*T*dr**3
cf=lambda f,i,k:CZ.from_dict({tuple(0 if j==i else a for j,a in enumerate(e)):v for e,v in f.to_dict().items()if e[i]==k})
def coeffs(f,w):
 out=[{}for _ in range(f.degrees()[w]+1)]
 for e,a in f.to_dict().items():
  k=e[w];out[k][e[:w]+(0,)+e[w+1:]]=a
 return [CZ.from_dict(d)for d in out]
def doit(case):
 EB=b*b+a*a-990 if case==3 else b
 en=(33*one,a+33,a+33,a+33)[case]
 xn=(a+33,33*one,33-a,b+33)[case]
 dB=2 if case==3 else 1
 red=lambda f:(f%EB)%EA
 def mul(*l):
  v=l[0]
  for q in l[1:]:v=red(v*q)
  return v
 def pw(x,n):
  p=one
  while n:
   if n&1:p=mul(p,x)
   n//=2
   if n:x=mul(x,x)
  return p
 epa=[pw(en,j)for j in range(5)];xpa=[pw(xn,j)for j in range(5)]
 pp=[mul(xpa[j],sum((D5[i]*66**(5-i)*epa[i-1-j]for i in range(j+1,6)),nil))for j in range(5)]
 assert sum(pp,nil)==0
 P=lambda X:sum(c*X**j*r**(4-j)for j,c in enumerate(pp))
 K0=8*P(S)-S*S*T*P(2);K,re=divmod(K0,S-2);assert re==0
 K=prim(K)
 M=prim(sum((mul(pp[j],mul(xn,raw[2*(j-1)])+mul(en,raw[2*(j-1)+1]))for j in range(1,5)),nil))
 first=red(F2.resultant(M,'z'))
 B,re=divmod(first,cuts);assert re==0
 B=prim(B)
 assert first.degrees()[3:]==(24,51) and B.degrees()[3:]==(17,30)
 kc=coeffs(K,3);L=kc[4]
 ic=coeffs(B,3);n=len(ic)-1
 # Cubic remainder of the quartic by coefficient-order Horner.
 dr=ic[-4:]
 W=one
 for j in range(n-4,-1,-1):
  W=mul(W,L);u,v,w,y=dr
  dr=[mul(W,ic[j])-mul(kc[0],y),mul(L,u)-mul(kc[1],y),mul(L,v)-mul(kc[2],y),mul(L,w)-mul(kc[3],y)]
 assert dr[3]!=0

 dc=dr+[nil]
 bb=[[nil for _ in range(4)]for _ in range(4)]
 for i in range(1,5):
  for j in range(i):
   w=mul(kc[i],dc[j])-mul(kc[j],dc[i])
   for h in range(i-j):bb[i-1-h][j+h]+=w
 Er=sum(((-1)**sum(a>b for i,a in enumerate(p)for b in p[i+1:])*mul(*(bb[i][j]for i,j in enumerate(p)))for p in permutations(range(4))),nil)
 ld=pw(L,3*n-8)

 CQ=fmpq_mpoly_ctx.get(('S','beta','alpha','z','r'))
 cv=lambda f:CQ.from_dict({(y,v,w,z,r):int(c)for (v,w,z,r,y),c in f.to_dict().items()})
 ra,rb=cv(EA),cv(EB)
 qred=lambda f:(f%rb)%ra
 ss=CQ.gen(0)
 basis=[(0,j,i,0,0)for j in range(dB)for i in range(4)]
 qcf=lambda f,k:CQ.from_dict({(0,*e[1:]):v for e,v in f.to_dict().items()if e[0]==k})
 def inverse(a):
  vv=[qred(a*CQ.from_dict({e:1})).to_dict()for e in basis]
  U=fmpq_mat([[d.get(e,0)for d in vv]for e in basis])
  c=U.solve(fmpq_mat([[int(i==0)]for i in range(len(basis))]))
  q=CQ.from_dict({e:c[i,0]for i,e in enumerate(basis)if c[i,0]!=0})
  assert qred(q*a)==1
  return q
 def divS(v,d):
  q=CQ.constant(0)
  n=d.degrees()[0];ll=inverse(qcf(d,n))
  while v!=0 and v.degrees()[0]>=n:
   j=v.degrees()[0];w=qred(qcf(v,j)*ll)*ss**(j-n)
   q+=w;v=qred(v-w*d)
  assert v==0
  return q
 J=divS(cv(Er),cv(ld))
 assert J.degrees()[0]==167
 K2=K.compose(b,a,z,CZ.constant(2),S)
 KS,rem=divmod(K.compose(b,a,z,S,S),S*S*T);assert rem==0
 KH,rem=divmod(red(K.resultant(Phi,'r')),S**4);assert rem==0
 assert K2.degrees()[4]==3 and KS.degrees()[4]==3 and KH.degrees()[4]==30
 assert K.compose(b,a,z,CZ.constant(0),CZ.constant(4))==0
 ART=mul(K2,KS,KS,KS,KH,S**36,(S-1)**8,(S-2)**12,T**7,(S-4)**2)
 assert ART.degrees()[4]==114
 Q=divS(J,cv(ART))
 assert Q.degrees()[0]==53

 return K,M,B,J,Q,K2,KS,KH
AT=[doit(i)for i in range(4)]

print('exact norms degree 167 and shared artifact degree 114 in four ordered-pair coefficient algebras',flush=True)

from flint import fmpz_mod_mpoly_ctx,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
from collections import Counter
def probe(p,eta,xi):
 Fp=fmpz_mod_poly_ctx(p)
 C=fmpz_mod_mpoly_ctx.get(('z','r','S'),modulus=p)
 z,r,S=C.gens()
 iv=lambda a:pow(a%p,-1,p)
 def v(x):
  return C.from_dict({tuple(ij):(int(fmpq(q).numerator)%p)*iv(int(fmpq(q).denominator))for ij,q in x})
 F2=v(data['F2']);H=v(data['H']);F1=v(data['F1']);Phi=v(data['Phi'])
 ii,jj=(66*eta-33)%p,(66*xi-33)%p
 if (2*eta)%p==1:case,aa,bb=0,jj,0
 elif (2*xi)%p==1:case,aa,bb=1,ii,0
 elif (eta+xi)%p==1:case,aa,bb=2,ii,0
 else:case,aa,bb=3,ii,jj
 assert (aa**4-990*aa*aa+179685)%p==0 and (4*aa**3-1980*aa)%p!=0
 if case==3:assert (aa*aa+bb*bb-990)%p==0 and bb!=0
 Kx,Mx,Bx,Jx,Qx,K2x,Ksx,KHx=AT[case]
 def red(f):
  d={}
  for (j,i,k,l,m),c in f.to_dict().items():
   key=(k,l,m);d[key]=(d.get(key,0)+int(c)*pow(aa,i,p)*pow(bb,j,p))%p
  return C.from_dict(d)
 def SP(f):
  return Fp([int(f.to_dict().get((0,0,j),0))for j in range(f.degrees()[2]+1)])
 def univ(f):
  q=[0]*(f.degrees()[0]+1)
  for (j,k,i,l,m),b in f.to_dict().items():
   assert l==m==0
   q[j]=(q[j]+(int(b.numerator)%p)*iv(int(b.denominator))*pow(aa,i,p)*pow(bb,k,p))%p
  return Fp(q)
 K,M,B,K2,Ks,KH=map(red,(Kx,Mx,Bx,K2x,Ksx,KHx))
 J,Qt=map(univ,(Jx,Qx))
 T=3*S*S-15*S+20
 d0=3*S**3-15*S*S+24*S-4;n0=6*S**3-26*S*S+36*S
 cut=r*r*(r-2)*(r-S)*S**3*(S-1)*(S-2)**5*T*(r*d0-n0)**3
 dif=F2.resultant(M,'z')
 assert dif%cut==0
 comp=dif//cut
 assert comp*B.leading_coefficient()==B*comp.leading_coefficient()
 assert SP(K.resultant(B,'r')).monic()==J.monic()
 K2,Ks,KH=map(SP,(K2,Ks,KH))
 assert K2.degree()==3 and Ks.degree()==3 and KH.degree()==30 and Qt.degree()==53 and J.degree()==167
 guard_scale=[K2,Ks,KH,Fp([-4,1]),SP(S),SP(S-1),SP(S-2),SP(T)]
 assert all(f.gcd(f.derivative()).degree()==0 and all(f.gcd(g).degree()==0 for g in guard_scale[i+1:])for i,f in enumerate(guard_scale))
 art=K2*Ks**3*KH*guard_scale[3]**2*guard_scale[4]**36*guard_scale[5]**8*guard_scale[6]**12*guard_scale[7]**7
 assert art.degree()==114 and J%art==0 and (J//art).monic()==Qt.monic()
 assert Qt.gcd(art).degree()==0 and Qt.gcd(Qt.derivative()).degree()==0
 get=lambda f,i,k:C.from_dict({tuple(0 if j==i else x for j,x in enumerate(e)):c for e,c in f.to_dict().items()if e[i]==k})
 lead=get(Phi,1,2);cn=get(Phi,1,1)
 total=Counter()
 for ty,fp in [('old2',K2),('oldS',Ks),('old0',guard_scale[3]),('double',KH),('ordinary',Qt)]:
  for f,m in fp.factor()[1]:
   assert m==1
   F=fq_default_ctx(modulus=f,var='s');Z=fq_default_poly_ctx(F);ss=F.gen()
   def evq(poly,idx,spec=None):
    aq=[F(0) for j in range(poly.degrees()[idx]+1)]
    for (i,j,k),v in poly.to_dict().items():
     a=F(int(v))*ss**k
     if spec is not None:a*=spec**j
     aq[(i,j,k)[idx]]+=a
    return Z(aq)
   ko,qo=evq(K,1),evq(B,1)
   assert ko.degree()==4
   total[ty]+=f.degree()
   if ty in ('old0','old2','oldS'):
    r0={'old0':F(0),'old2':F(2),'oldS':ss}[ty]
    rr=ko.gcd(qo*(Z.gen()-r0))
    assert rr.degree()==1 and rr(r0)==0
    continue
   gg=ko.gcd(qo)
   assert gg.degree()==1
   r0=-gg[0]/gg[1]
   k0=evq(F2,0,r0);m0=evq(M,0,r0)
   assert k0.degree()==2 and m0.degree()==4
   ggz=k0.gcd(m0)
   assert ggz.degree()==1
   z0=-ggz[0]/ggz[1]
   assert r0 not in (0,1,2,ss) and z0 not in (0,1,2,ss,r0)
   assert ss not in (0,1,2) and 3*ss*ss-15*ss+20!=0
   assert evq(cut,0,r0)(0)!=0
   if ty=='double':
    ph=evq(Phi,1)
    assert ph.degree()==2 and ko.gcd(ph)==gg
    assert z0==-evq(cn,0,r0)(0)/evq(lead,0,r0)(0)-r0
    assert evq(F1,0,r0)(z0)==0 and evq(H,0,r0)(z0)==0
    continue
   assert ty=='ordinary'
   dd=3*ss**3-15*ss*ss+24*ss-4
   nn=6*ss**3-26*ss*ss+36*ss
   hr=evq(H,0,r0)(z0);fr=evq(F1,0,r0)(z0)
   assert hr!=0 and fr!=0
   c=-fr/((ss-2)*hr)
   U=lambda x:c*x*x*(dd*x-nn)
   uz=(U(z0)-U(r0))/(z0-r0)
   uu=[U(r0)-uz*r0,uz]
   assert clean_test(p,eta,F,Z,ss,F(xi)/r0,r0+z0,r0*z0,uu)==('clean10',4,0)
 assert dict(total)=={'old2':3,'oldS':3,'old0':1,'double':30,'ordinary':53}
for eta,xi in ((849,216),(216,849),(216,1482),(216,337)):
 probe(1697,eta,xi)
print('all four selected ordered-pair places: exact old-label and double-conic witnesses; 212 guarded scales fail clean10',flush=True)
