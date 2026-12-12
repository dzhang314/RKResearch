# Nonzero-leader raw pair: one physical raw receiver cannot be at the shared host.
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

rr0g=(r-s1)*(r-s2)*(r-S)
zg0=(z-s1)*(z-s2)*(z-S)
lg1=(z-s2)*(z-S)/(S-1)
lg2=(z-s1)*(z-S)/(2-S)
lgS=(z-s1)*(z-s2)/((S-1)*(S-2))
kS=(S**3*T/8+fmpq(3,2)*W[3])/V[3]
Vnew=Rat(-F1,(S0-2)*Hx)*z*z*(z*Rat(D0p)-Rat(N0p))
Wnew=Wa(z,Vnew)
cc=[]
for j in range(5):
 mj=r**(4-j)*((1-r)*lg1+2**j*(-fmpq(1,2)*(2-r)*lg2+(S-r)*kS*lgS))
 dif=(rr0g*mj-zg0*mj.at(r))/(z-r)
 assert not dif.d.degrees()[0]
 cc.append(rr0g*r**(4-j)*(z**(j+1)+fmpq(3,2)*2**j*Wnew)-Vnew*dif)
delta=C.constant(1)
for v in cc:delta=(delta//delta.gcd(v.d))*v.d
vs=[v.n*(delta//v.d)for v in cc]
g=vs[0]
for v in vs[1:]:g=g.gcd(v)
vvs=[v//g for v in vs]

q,rr=divmod(delta,(S0-2)*(S0-1)*Hx)
assert rr==0 and q.degrees()==(0,0,0,0)
q,rr=divmod(g,(r0-2)*(r0-1)*(r0-S0)*z0*(z0-2)*(z0-1))
assert rr==0 and q.degrees()==(0,0,0,0)
xx=-B1-r0*B2
def dzfact(f):
 k=f.degrees()[0]
 v=sum((co(f,0,i)*xx**i*B2**(k-i)for i in range(k+1)),C.constant(0))
 while v!=0 and v.degrees()[1]>=2:
  m=v.degrees()[1]
  v=B2*v-co(v,1,m)*r0**(m-2)*Pdouble
 return v
assert all(dzfact(f)==0 for f in (F1,Hx,F2,*vvs))
def ex(f):
 return [(list(map(int,k[:3])),str(c))for k,c in f.to_dict().items()]
data={'F2':ex(F2),'M':list(map(ex,vvs)),'H':ex(Hx),'F1':ex(F1),'Phi':ex(Pdouble)}
print('shared-host raw marker normalized with only actual guards, exact double-conic witnesses',flush=True)
from flint import fmpz_mpoly_ctx,fmpq_mpoly_ctx,fmpq
from math import gcd,lcm,isqrt
from time import monotonic
C=fmpz_mpoly_ctx.get(('a','z','r','S'))
a,z,r,S=C.gens()
eta=a+33
E4=a**4-990*a*a+179685
T=3*S*S-15*S+20
D5=[-1,20,-120,300,-330,132]
den=lcm(*(int(fmpq(q).denominator)for row in (data['F2'],*data['M']) for ij,q in row))
def v(a):return C.from_dict({(0,*ij):int(fmpq(q)*den)for ij,q in a})
F2=v(data['F2']);raw=[v(q)for q in data['M']]
def prim(q):
 g=gcd(*(int(v)for v in q.to_dict().values()));assert g%1697!=0
 return q//g
F2=prim(F2)
cuts=r*r*(r-2)*(r-S)*S**3*(S-1)*(S-2)**5*T*(r*(3*S**3-15*S*S+24*S-4)-(6*S**3-26*S*S+36*S))

assert all(isqrt(v)**2!=v for v in (990**2-4*179685,179685))
Phi=prim(v(data['Phi']))
AT=[]
for E in (a,E4):
 red=lambda f:f%E
 es=[red(eta**i)*66**(4-i)for i in range(5)]
 assert red(sum(c*eta**j*66**(5-j)for j,c in enumerate(D5)))==0
 p=[sum(D5[i]*es[i-1]for i in range(j+1,6))for j in range(5)]
 P=lambda X:sum(c*X**j*r**(4-j)for j,c in enumerate(p))
 K0=8*P(S)-S*S*T*P(2)
 assert K0%(S-2)==0
 K=prim(red(K0//(S-2)))
 M=prim(red(sum(c*x for c,x in zip(p,raw))))
 zi=red(F2.resultant(M,'z'))
 B,rem=divmod(zi,cuts);assert rem==0
 B=prim(B)
 J=prim(red(K.resultant(B,'r')))
 K2=K.compose(a,z,C.constant(2),S)
 Ks0=K.compose(a,z,S,S)
 Ks,rem=divmod(Ks0,S*S);assert rem==0
 KH,rem=divmod(red(K.resultant(Phi,'r')),S**4);assert rem==0
 assert K2.degrees()[3]==3 and Ks.degrees()[3]==5 and KH.degrees()[3]==30
 assert K.compose(a,z,C.constant(0),C.constant(4))==0
 assert J.degrees()[3]==153
 target=red(K2*Ks*KH*S**32*(S-1)**8*(S-2)**12*T**4*(S-4)**2)
 CF=fmpq_mpoly_ctx.get(('S','a','z','r'))
 cv=lambda g:CF.from_dict({(j,b,c,d):int(v)for (b,c,d,j),v in g.to_dict().items()})
 ef=cv(E)
 # Polynomial division in S in the true coefficient field, not treating
 # the alpha variable as independent.
 def cs(f,j):
  return CF.from_dict({(0,*ij[1:]):v for ij,v in f.to_dict().items()if ij[0]==j})
 s0=CF.gen(0);alpha0=CF.gen(1)
 from flint import fmpq_poly
 ep=fmpq_poly([179685,0,-990,0,1] if E!=a else [0,1])
 n=target.degrees()[3];u=cs(cv(target),n)
 co0=fmpq_poly([u.to_dict().get((0,i,0,0),0)for i in range(u.degrees()[1]+1)])
 gh,uu,_=co0.xgcd(ep);assert gh.degree()==0 and gh[0]!=0
 iv0=CF.from_dict({(0,i,0,0):w for i,w in enumerate((uu/gh[0]).coeffs())if w!=0})
 left=cv(J);Q=CF.constant(0);tar=cv(target)
 while left!=0 and left.degrees()[0]>=n:
  j=left.degrees()[0];q=(cs(left,j)*iv0)%ef
  Q+=s0**(j-n)*q
  left=(left-s0**(j-n)*q*tar)%ef
 assert left==0 and Q.degrees()[0]==53
 AT.append((K,M,J,B,K2,Ks,KH,Q))
print('both exact host-receiver projections are degree 153 with a degree-100 guarded divisor',flush=True)
from flint import fmpq,fmpz_mod_mpoly_ctx,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
from collections import Counter

def probe(p,eta):
 Fp=fmpz_mod_poly_ctx(p)
 C=fmpz_mod_mpoly_ctx.get(('z','r','S'),modulus=p)
 z,r,S=C.gens()
 iv=lambda a:pow(a%p,-1,p)
 def v(x):
  return C.from_dict({tuple(ij):(int(fmpq(q).numerator)%p)*iv(int(fmpq(q).denominator))for ij,q in x})
 F2=v(data['F2']);H=v(data['H']);F1=v(data['F1']);Phi=v(data['Phi'])
 aa=(66*eta-33)%p;idx=0 if 2*eta%p==1 else 1
 if idx:assert (aa**4-990*aa*aa+179685)%p==0 and (4*aa**3-1980*aa)%p!=0
 Kx,Mx,Jx,Bx,K2x,Ksx,KHx,Qx=AT[idx]
 def red(f):
  d={}
  for (i,j,k,l),c in f.to_dict().items():
   key=(j,k,l);d[key]=(d.get(key,0)+int(c)*pow(aa,i,p))%p
  return C.from_dict(d)
 def SP(f):
  return Fp([int(f.to_dict().get((0,0,j),0))for j in range(f.degrees()[2]+1)])
 K,M,J,B,K2,Ks,KH=map(red,(Kx,Mx,Jx,Bx,K2x,Ksx,KHx))
 qco=[0]*(Qx.degrees()[0]+1)
 for (j,i,k,l),b in Qx.to_dict().items():
  assert k==l==0
  qco[j]=(qco[j]+(int(b.numerator)%p)*iv(int(b.denominator))*pow(aa,i,p))%p
 Qt=Fp(qco)
 T=3*S*S-15*S+20
 d0=3*S**3-15*S*S+24*S-4;n0=6*S**3-26*S*S+36*S
 cut=r*r*(r-2)*(r-S)*S**3*(S-1)*(S-2)**5*T*(r*d0-n0)
 dif=F2.resultant(M,'z')
 assert dif%cut==0
 comp=dif//cut
 assert comp*B.leading_coefficient()==B*comp.leading_coefficient()
 assert SP(K.resultant(B,'r')).monic()==SP(J).monic()
 K2,Ks,KH=map(SP,(K2,Ks,KH))
 assert K2.degree()==3 and Ks.degree()==5 and KH.degree()==30 and Qt.degree()==53
 guard_scale=[K2,Ks,KH,Fp([-4,1]),SP(S),SP(S-1),SP(S-2),SP(T)]
 assert all(f.gcd(f.derivative()).degree()==0 and all(f.gcd(g).degree()==0 for g in guard_scale[i+1:])for i,f in enumerate(guard_scale))
 art=K2*Ks*KH*guard_scale[3]**2*guard_scale[4]**32*guard_scale[5]**8*guard_scale[6]**12*guard_scale[7]**4
 assert art.degree()==100 and SP(J)%art==0 and (SP(J)//art).monic()==Qt.monic()
 assert Qt.gcd(art).degree()==0 and Qt.gcd(Qt.derivative()).degree()==0
 get=lambda f,i,k:C.from_dict({tuple(0 if j==i else x for j,x in enumerate(e)):c for e,c in f.to_dict().items()if e[i]==k})
 lead=get(Phi,1,2);cn=get(Phi,1,1)
 total=Counter()
 for ty,fp in [('old2',K2),('oldS',Ks),('old0',guard_scale[3]),('double',KH),('ordinary',Qt)]:
  for f,m in fp.factor()[1]:
   assert m==1
   F=fq_default_ctx(modulus=f,var='s');Z=fq_default_poly_ctx(F);ss=F.gen()
   def evq(poly,idx,spec=None):
    aa=[F(0) for j in range(poly.degrees()[idx]+1)]
    for (i,j,k),v in poly.to_dict().items():
     a=F(int(v))*ss**k
     if spec is not None:a*=spec**j
     aa[(i,j,k)[idx]]+=a
    return Z(aa)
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
   assert clean_test(p,eta,F,Z,ss,F(eta)/r0,r0+z0,r0*z0,uu)==('clean10',4,0)
 assert dict(total)=={'old2':3,'oldS':5,'old0':1,'double':30,'ordinary':53}
 print('actual old-label and double-conic artifacts recovered; all 53 ordinary scales fail clean10 at host residue',eta,flush=True)
for eta in (849,216):probe(1697,eta)
