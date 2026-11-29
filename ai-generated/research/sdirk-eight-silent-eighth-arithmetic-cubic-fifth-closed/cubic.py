import sys,itertools
from pathlib import Path
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sdirk-eight-silent-eighth-star-four-gauss-contacts'))
from contacts import *
from fifth_graph import divs,gcds
@lru_cache(None)
def make():
 (Ea,Et,Pa,Pt,Qf,J,rs),(AA,BB,m,ha0,hb0,H0,D0,RA,RT,ellY,_,_)=geometry('arithmetic')
 yy0=rd(6+4*tt-ss)
 assert Az(RA,4,yy0)==RA and Az(RT,4,yy0)==RT and gcds(RA,RT)==1
 G,re=divs(Az(Pa,5,yy0),RA);assert not re and rd(RT*G)==Az(Pt,5,yy0)
 A,B,ha,hb,H,y,h5,D,G=[shrink(k) for k in (AA,BB,ha0,hb0,H0,yy0,Az(H0,4,yy0),D0,G)]
 a,b,q,q5=g*A,g*B,g*s,g*y;x=1-g;c=red(x-g*u);kk=red(1+2*u-u*u)
 C0=red(g*g*(B-A)*(s-A)*(s-B));Delta=red(C0*H);e3=red((y-A)*(y-B)*(y-s))
 Y=(a,b,q,x);V=reduce_red(Y[j]-Y[i] for i,j in combinations(range(4),2))
 w=(red(Delta*inv_constant(ha))**2,red(Delta*inv_constant(hb))**2,red(C0*C0))
 sites=(a,b,q,q5);norm=(A,B,s,y);den=[red(H**2*h5**2*inv_constant(ha)**2),red(H**2*h5**2*inv_constant(hb)**2),h5**2,H**2]
 def K3(x,e):
  e1,x1=e-Q(1,2),x-Q(1,2);e2,x2=e*e-e+Q(1,6),x*x-x+Q(1,6)
  return red(1+12*x1*e1+180*x2*e2+2800*ev(L3,x)*ev(L3,e))
 W,Co,Mo=[],[],[]
 for i in range(3):
  def SX(w):return red(w*ev(L4,w) if i==0 else -ev(L4,w) if i==1 else ev(L3,w))
  Sa,Sb,Sq=[SX(w) for w in (a,b,q)]
  def F(w):return red((s-B)*H*inv_constant(ha)*Sa*(w-b)*(w-q)-(s-A)*H*inv_constant(hb)*Sb*(w-a)*(w-q)+(B-A)*Sq*(w-a)*(w-b))
  W.append(red(h5*F(q5)-Delta*SX(q5)))
  Ry=zero;M=zero
  for j,e in enumerate(Y):
   O=[k for k0,k in enumerate(Y) if k0!=j]
   Vj=red((-1)**(3-j)*reduce_red(O[c]-O[b] for b,c in combinations(range(3),2)))
   z=red(w[j]*SX(e)) if j<3 else red(r*F(x))
   Ry-=red(Vj*reduce_red(q5-w for w in O)*z*ev(L4,e))
   O=[k for k0,k in enumerate(norm) if k0!=j]
   Vj=red((-1)**(3-j)*reduce_red(O[c]-O[b] for b,c in combinations(range(3),2)))
   wj=sites[j];M+=red(Vj*den[j]*SX(wj)*red(ev(L4,x)*K3(c,wj)-ev(L4,c)*K3(x,wj)))
  Co.append(red(V*Delta*F(q5)*ev(L4,q5)+h5*Ry));Mo.append(red(M))
 guard=((g,2),(s-A,4),(s-B,4),(x-a,2),(x-b,2),(c-a,2),(c-b,2),(x-q,4),(c-q,4),(y-A,4),(y-B,4),(y-s,4),(x-q5,4),(c-q5,4),(H,4),(h5,4),(D,4),(r,3))
 return (*fourth_row('arithmetic'),W,Co,Mo),guard,G
from flint import fmpq_poly,fmpq_mat
def pvar(f):
 assert all(not(i or j or r or s) for i,j,k,r,s in f.to_dict())
 return fmpq_poly([f.to_dict().get((0,0,i,0,0),0) for i in range(f.degrees()[2]+1)])
def liftg(f):return C.from_dict({(0,0,i,0,0):q for i,q in enumerate(f.coeffs())})
def mon(f):return f/f.leading_coefficient()
@lru_cache(None)
def prim():
 _,_,G=make();a,b=[pvar(coeff(G,0,i)) for i in (0,1)];N=mon(a*a-b*b/2)
 d,h,_=b.xgcd(N);assert d==1
 T=(-a*h)%N
 assert (T*T-Q(1,2))%N==0 and (a+b*T)%N==0
 ints=[int(q*2822400) for q in N.coeffs()]
 assert ints==[-7,160,7120,-276000,3015840,-13036800,23385600,-16934400,2822400]
 rr=nmod_poly(ints,37);assert rr.degree()==8 and [(v.degree(),m) for v,m in rr.factor()[1]]==[(8,1)]
 # All three u-cubic roots are real; its only possible rational roots +/-1,+/-2 fail.
 ur=fmpq_poly([2,-1,-4,1]);assert all(ur(i) for i in (1,-1,2,-2))
 print('irreducible gamma primitive, primitive integer coefficients',ints,'irreducible mod 37; compositum degree 24',flush=True)
 return liftg(N),liftg(T),N
def R(f):
 n,T,_=prim()
 # Once all inputs are converted t is absent.  Converted g powers remain reduced.
 return ((coeff(f,0,0)+T*coeff(f,0,1))%n)%UM if f.degrees()[0]>0 else (f%n)%UM
def iv(f):
 n,T,_=prim()
 assert not any(i or r or s for i,j,k,r,s in f.to_dict())
 ex=[(0,j,i,0,0) for j in range(3) for i in range(8)]
 cols=[R(f*C.from_dict({e:1})).to_dict() for e in ex];M=fmpq_mat([[col.get(e,0) for col in cols] for e in ex])
 v=M.solve(fmpq_mat([[int(not i)] for i in range(24)]));inv=C.from_dict({e:v[i,0] for i,e in enumerate(ex)});assert R(f*inv)==1
 return inv
def divs0(f,gu):
 """Polynomial division in K[z][s], with a nonzero scalar leading coefficient in K."""
 h=gu.degrees()[4];lc=iv(coeff(gu,4,h));q=zero
 while f and (n:=f.degrees()[4])>=h:
  w=R(coeff(f,4,n)*lc)*s**(n-h);q+=w;f=R(f-w*gu)
 assert not f
 return q
def detf(V):
 a,b,c=V
 return R(sum((R(a[i]*b[(i+1)%3]-b[i]*a[(i+1)%3])*c[(i+2)%3] for i in range(3)),zero))
def syl0(f,h):
 n,m=f.degrees()[3],h.degrees()[3]
 a=[coeff(f,3,j) for j in reversed(range(n+1))];b=[coeff(h,3,j) for j in reversed(range(m+1))]
 V=[[zero]*j+a+[zero]*(m-j-1) for j in range(m)]+[[zero]*j+b+[zero]*(n-j-1) for j in range(n)]
 E={0:one}
 for row in V:
  D={}
  for mask,v in E.items():
   for j,w in enumerate(row):
    if w and not mask&(1<<j):
     k=mask|1<<j;D[k]=D.get(k,zero)+(-1)**((mask>>(j+1)).bit_count())*R(w*v)
  E={k:R(v) for k,v in D.items()}
 return E[(1<<(n+m))-1]
S={
 (0,1,4):((1,1),(2,1),(9,1),(10,1),(11,1)),
 (0,2,4):((1,3),(2,3),(7,1),(9,1),(10,1),(11,1),(14,1)),
 (0,4,5):((1,3),(2,3),(7,1),(9,2),(10,2),(11,2),(12,1),(14,1),(16,1)),
 (0,4,6):((1,2),(2,2),(9,2),(10,2),(11,2),(14,1),(15,1))}
T0=(((0,1,4),(0,2,4),((1,4),(2,4),(7,1),(8,2),(12,1),(14,2),(16,3))),
    ((0,4,5),(0,4,6),((1,2),(2,2),(7,1),(12,1),(14,2),(15,1),(16,1))))
@lru_cache(None)
def parents():
 M,guards,G=make();RGS=[R(v) for v,i in guards];data={}
 def strip(f,ex):
  for i,n in ex:
   for _ in range(n):
    H=divs0(f,RGS[i]);assert R(H*RGS[i])==f;f=H
  return f
 for tag,ex in S.items():
  f=detf([[R(k) for k in M[j]] for j in tag]);h=strip(f,ex)
  print('original shape minor',tag,'degrees (s,z)',tuple(f.degrees()[i] for i in (4,3)),'denominators',ex,'retained degrees',tuple(h.degrees()[i] for i in (4,3)),flush=True);data[tag]=h
 ret=[]
 for aa,bb,ex in T0:
  h=syl0(data[aa],data[bb]);f=strip(h,ex)
  assert f.degrees()[3:]==(0,12);ret.append(f)
  print('exact z-Sylvester',aa,bb,'size',data[aa].degrees()[3]+data[bb].degrees()[3],'raw/deflated s-degree',h.degrees()[4],f.degrees()[4],'denominators',ex,flush=True)
 return ret
def vc(f,h,p):
 d,a,b=f.xgcd(h);assert d==1 and a*f+b*h==1
 seq=[[int(x) for x in z.coeffs()] for z in (f,h,a,b)]
 digest=sha256((';'.join(','.join(map(str,z)) for z in seq)).encode()).hexdigest()
 return seq,digest
def replay():
 M,guard,G=make();z=parents();N,T,_=prim()
 for p,t0,u0,v in ((1129,926,238,672),(1783,79,191,1650)):
  assert not mod(N,p,t0,u0,v) and not mod(T-t,p,t0,u0,v) and (u0**3-4*u0**2-u0+2)%p==0
  a,b=[up(mod(f,p,t0,u0,v),p) for f in z]
  assert a.degree()==b.degree()==12
  seq,ds=vc(a,b,p)
  print('degree-preserving place',p,(t0,u0,v),'genuine s-parent degrees',a.degree(),b.degree(),'LC',int(a.leading_coefficient()),int(b.leading_coefficient()),'Bezout',ds,flush=True)
  if args.vectors and p==1129:emit(seq)
if __name__=='__main__':replay()
