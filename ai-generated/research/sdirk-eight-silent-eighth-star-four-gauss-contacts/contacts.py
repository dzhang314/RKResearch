"""Exact full star-amplitude fifth comparisons and four physical Gauss-contact closures."""
import argparse,sys
from pathlib import Path
from hashlib import sha256
ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--graph',type=Path,default=Path(__file__).resolve().parent.parent/'sdirk-eight-silent-one-eight-reverse-live-quadratic-T-arithmetic-fifth-cross-zero')
ap.add_argument('--vectors',action='store_true')
args=ap.parse_args();sys.dont_write_bytecode=True;sys.path.insert(0,str(args.graph))
from fifth_rows import *
from itertools import combinations
from time import monotonic
from flint import nmod_mpoly_ctx,nmod_poly
@lru_cache(None)
def star():
 (EA,ET,PA,PT,Q5,J,RS),(AA,BB,mm,ha0,hb0,H,D,RA,RT,ellY,_,_)=geometry('star')
 yy0=(3*ss-1)/2
 E,M=[shrink(v) for v in (rd(4*Az(EA,5,yy0)),rd(4*Az(EA,5,yy0)*Az(H,4,yy0)-4*(yy0-AA)*(yy0-BB)*(yy0-ss)*Az(PA,5,yy0)))]
 A,B,ha,hb,H,y=[shrink(k) for k in (AA,BB,ha0,hb0,H,yy0)]
 a,b,q,q5=g*A,g*B,g*s,g*y;x=1-g;c=red(x-g*u);kk=red(1+2*u-u*u)
 C0=red(g*g*(B-A)*(s-A)*(s-B));Delta=red(C0*H);e3=red((y-A)*(y-B)*(y-s))
 Y=(a,b,q,x);V=reduce_red(Y[j]-Y[i] for i,j in combinations(range(4),2))
 rs=[]
 for i in range(3):
  def SX(w):return red(w*ev(L4,w) if i==0 else -ev(L4,w) if i==1 else ev(L3,w))
  Sa,Sb,Sq=[SX(w) for w in (a,b,q)]
  def F(w):return red((s-B)*H*inv_constant(ha)*Sa*(w-b)*(w-q)-(s-A)*H*inv_constant(hb)*Sb*(w-a)*(w-q)+(B-A)*Sq*(w-a)*(w-b))
  rs.append(red(M*F(q5)-Delta*E*SX(q5)))
 M=(*fourth_row('star'),rs)
 gauges=((g,2),(s-A,4),(s-B,4),(x-a,2),(x-b,2),(c-a,2),(c-b,2),(x-q,4),(c-q,4),(y-A,4),(y-B,4),(y-s,4),(x-q5,4),(c-q5,4),(H,4),(r,3))
 return M,gauges,(A,B,H,x,q,c)
def syl(f,h,i):
 n,m=f.degrees()[i],h.degrees()[i];a=[coeff(f,i,j) for j in reversed(range(n+1))];b=[coeff(h,i,j) for j in reversed(range(m+1))]
 V=[[zero]*j+a+[zero]*(m-1-j) for j in range(m)]+[[zero]*j+b+[zero]*(n-1-j) for j in range(n)]
 D={0:one}
 for row in V:
  dn={}
  for k,c0 in D.items():
   for j,H in enumerate(row):
    if not H or k&(1<<j):continue
    nn=k|1<<j;dn[nn]=dn.get(nn,zero)+(-1)**((k>>(j+1)).bit_count())*red(c0*H)
  D=dn
 return D[(1<<(n+m))-1]
# Exact factors in the printed order, all source units already paid.
ex={
 (0,2,4):(6,3,3,1,1,0,0,1,0,1,1,1,0,0,1,0),
 (1,2,4):(6,3,3,0,0,1,1,0,1,1,1,1,0,0,1,0),
 (0,1,2):(4,2,2,1,1,1,1,1,1,0,0,0,0,0,0,0),
 (0,1,4):(3,1,1,0,0,0,0,0,0,1,1,1,0,0,0,0)}
pex=[(10,4,4,1,1,1,1,1,1,0,0,0,0,0,1,0),(7,6,6,1,1,1,1,1,1,0,0,0,0,0,4,0)]
pairs=[((0,2,4),(1,2,4)),((0,1,2),(0,1,4))]
def exact():
 M,guards,_=star();initial={}
 def known(F,ns):
  for (d,i),n in zip(guards,ns):
   for j in range(n):
    q=try_divisor(F,d,i);assert q is not None and red(q*d)==F;F=q
  return F
 for v,fac in ex.items():initial[v]=known(mat_minor(*[M[i] for i in v]),fac)
 assert [initial[v].degrees()[2:] for v in ex]==[(25,2,17),(25,2,17),(20,3,17),(19,2,17)]
 B=[]
 for pair,ns,raw,trim in zip(pairs,pex,[(92,0,48),(85,0,55)],[(76,0,35),(72,0,29)]):
  r=syl(*(initial[v] for v in pair),3);assert r.degrees()[2:]==raw
  q=known(r,ns);assert q.degrees()[2:]==trim;B.append(q)
  print('exact',pair,'fixed degree',raw,'true guard exponents',ns,'retained',trim,flush=True)
 return M,guards,initial,B

def mod(F,p,tt,uu,gg):
 V=nmod_mpoly_ctx.get(('s','z'),p);d={}
 for (t,u,g,z,s),a in F.to_dict().items():
  assert int(a.q)%p
  e=s,z;d[e]=(d.get(e,0)+int(a.p)*pow(int(a.q),-1,p)*pow(tt,t,p)*pow(uu,u,p)*pow(gg,g,p))%p
 return V.from_dict(d)
def ini(inputs,tag):
 M,guards,original,big=inputs
 f=det(*(M[i] for i in tag))
 for v,n in zip(guards,ex[tag]):
  if n:
   d,r=divmod(f,v**n);assert not r;f=d
 if original:assert original[tag]==f
 return f
def det(A,B,C):
 return sum((A[i]*(B[(i+1)%3]*C[(i+2)%3]-B[(i+2)%3]*C[(i+1)%3]) for i in range(3)),A[0].context().constant(0))
def fixed(f,q,n,m):
 # Fixed R sizes over Fp[s], not a generic-degree extrapolation at a fiber.
 d,e=f.degrees()[1],q.degrees()[1]
 if d<0 or e<0 or (d<n and e<m):return f.context().constant(0)
 assert d<=n and e<=m
 def lc(f,d):return f.context().from_dict({(k[0],0):v for k,v in f.to_dict().items() if k[1]==d})
 h=f.resultant(q,1)
 if d<n:h*=((-1)**m*lc(q,e))**(n-d)
 if e<m:h*=lc(f,d)**(m-e)
 return h
def up(f,p):
 assert not f or f.degrees()[1]==0
 return nmod_poly([f.to_dict().get((i,0),0) for i in range(f.degrees()[0]+1)],p)
def sample(inputs,p):
 M,guards,original,big=inputs
 mi={k:ini(inputs,k) for k in ex};H=[]
 for j,tt in enumerate(pairs):
  n,m=((2,2),(3,2))[j]
  h=fixed(*(mi[i] for i in tt),n,m)
  for v,k in zip(guards,pex[j]):
   if k:h,rem=divmod(h,v**k);assert not rem
  if big:assert h==big[j]
  H.append(up(h,p))
 h,l=H;assert (h.degree(),l.degree())==(35,29)
 # All further projections are genuine fixed-degree necessary equations;
 # an actual s makes them zero without requiring the terminal ratio integral.
 aup=[1,1,1,2,0];aux=[l];base=mi[(0,1,2)]
 for tag in combinations(range(5),3):
  if tag==(0,1,2):continue
  q=det(*(M[i] for i in tag))
  aux.append(up(fixed(base,q,3,sum(aup[i] for i in tag)),p))
 # Different linear combinations address rank losses of individual minors.
 # A nonzero scalar gcd remains legitimate without any true pivot at s.
 for h0 in range(1,p):
  b=sum((v*pow(h0,i,p) for i,v in enumerate(aux)),nmod_poly([],p))%h
  d,U,V=h.xgcd(b)
  if d==1:break
 else:raise AssertionError('surviving fiber')
 assert U*h+V*b==1
 seq=[[int(v) for v in f.coeffs()] for f in (h,b,U,V)]
 return (h0,seq)
def gamma_list(p,tt,uu):
 assert all(p%n for n in range(2,1+int(p**.5))) and (2*tt*tt-1)%p==(uu**3-4*uu**2-uu+2)%p==0 and (4*tt*(3*uu*uu-8*uu-1))%p
 nodes=[v for v in range(p) if (70*v**4-140*v**3+90*v*v-20*v+1)%p==0];assert len(nodes)==4
 for side in ('c2','c3','c9','c10'):
  for a in nodes:
   if side in ('c2','c3'):g=a*pow((2+2*tt) if side=='c2' else (2-2*tt),-1,p)%p
   else:g=(1-a)*(pow(1+uu,-1,p) if side=='c9' else 1)%p
   yield side,a,g
def finite(system,place):
 M,guards,original,big=system
 p,tt,uu=place;allseq=[]
 for side,a,gg in gamma_list(*place):
  m=lambda f:mod(f,p,tt,uu,gg)
  IN=[[list(map(m,row)) for row in M],[m(v) for v,i in guards],{k:m(f) for k,f in original.items()},list(map(m,big))]
  scalar,seq=sample(IN,p)
  print(side,a,gg,'degree,lead first parent',len(seq[0])-1,seq[0][-1],'aux mix',scalar,'Bezout degrees',*(len(z)-1 for z in seq[1:]))
  allseq.append(seq)
  if args.vectors and p==1129:emit(seq)
 digest=sha256(('|'.join(';'.join(','.join(map(str,f)) for f in seq) for seq in allseq)).encode()).hexdigest()
 print('all 16 complete component digests',place,digest,flush=True)
def emit(seq):
 f,q,a,b=seq;P=[0]*(max(len(f)+len(a),len(q)+len(b))-1)
 for u,v in ((f,a),(q,b)):
  for i,x in enumerate(u):
   for j,y in enumerate(v):P[i+j]+=x*y
 P[0]-=1;assert all(z>=0 and z%1129==0 for z in P)
 print('VECTOR',str([f,q,a,b,[z//1129 for z in P]]))
if __name__=='__main__':
 system=exact()
 for place in ((1129,203,238),(1783,79,191)):finite(system,place)
