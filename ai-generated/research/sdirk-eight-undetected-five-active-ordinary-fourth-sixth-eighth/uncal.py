"""An independent raw ordinary moment pencil and trial-amplitude recovery of the fifth and sixth equations."""
from fibers import *
from receipt import CONTROL
from functools import lru_cache
def mpol(pe):
 co=[pe[0]*0+1]
 for e in pe:co=[-e*co[0]]+[co[k-1]-e*co[k] for k in range(1,len(co))]+[co[-1]]
 return co
def compare(fr,re,p,v,s):
 R=nmod_mpoly_ctx.get(('t','u'),p);t,u=R.gens();U=1+t;d=2-u if re=='star' else 2*u
 co=mpol([t*0+s,t-d,t-u,t]);a,b,c,e=[sum(z*U**i*pow(i+j+1,-1,p) for i,z in enumerate(co)) for j in range(4)];f=a*c-b*b;g=a*e-b*c;h=b*e-c*c
 def height(z,w):
  D=z.resultant(w,1).to_dict();assert all(j==0 for i,j in D)
  return nmod_poly([int(D.get((k,0),0)) for k in range(max(i for i,j in D)+1)],p)
 P=height(f,g);Q=height(f,h);H=P.gcd(Q);u0=nmod_poly([1,1],p)
 while not H%u0:H=H//u0
 return H//H.gcd(H.derivative())
def physical(F,Y,fr,re,p,v,g,pe):
 x=Y.gen();U=1/g;t=U-1;assert pe[1]==t;co=mpol(pe[:4]);m=[sum((a*U**i/(i+j+1) for i,a in enumerate(co)),F(0)) for j in range(4)];assert not m[0].is_zero() and U*m[1]/m[0]==pe[4] and (m[0]*m[2]-m[1]**2).is_zero() and (m[1]*m[3]-m[2]**2).is_zero()
 bs=[]
 for i,e in enumerate(pe):
  f=L.prod(Y.one(),[(x-z)/(e-z) for j,z in enumerate(pe) if i!=j]);b=sum((a*U**j/(j+1) for j,a in enumerate(f.coeffs())),F(0));assert not b.is_zero();bs.append(b)
 for j in range(8):assert sum((b*z**j for b,z in zip(bs,pe)),F(0))==U**j/(j+1)
def head(E,Y,fr,v,g,nd,hs,alA,alT):
 x=Y.gen();a,b=nd[:2];ha,hb=hs[:2];m=E(0) if fr=='star' else E(1+6*v)/2;L4=L.leg(g*x)[0];L0=L.ips(x,[a,b],[L4(a)/ha,L4(b)/hb]);LA=L.ips(x,[a,b],[E(1),(hb+m*ha)/hb]);LT=L.ips(x,[a,b],[(a**3-a**4/4+2*ha)/ha,(b**3-b**4/4+2*hb+m*a**3)/hb]);return L4,L0,LA,LT
def fifth(E,Y,g,fr,p,v,s,data):
 J,ba,bt,ea,et,ha,hb,alA,alT=data;a,b=E(2+2*v),E(2-2*v if fr=='star' else 3+4*v);nd=[a,b,s];hs=[ha,hb,E(0)];x=Y.gen();L4,ell,la,lt=head(E,Y,fr,v,g,nd,hs,alA,alT);N=L.prod(Y.one(),[x-e for e in nd])
 def rd(y,h):
  w,t=L.literal(E,x,nd,hs,y,h);H=L4(y)-h*ell(y);return [w-h*la(y)-alA*H,t-h*lt(y)-alT*H]
 def eval(y):
  a=rd(y,E(0));c=rd(y,E(1));return a+[j-i for i,j in zip(a,c)]
 tr=[E(i) for i in range(8)];ev=[eval(j) for j in tr];pol=[L.ips(x,tr[:6],[q[j] for q in ev[:6]]) for j in range(4)];assert all(f(i)==ev[k][j] for j,f in enumerate(pol) for k,i in enumerate(tr[6:],6));assert pol==[ba,bt,ea,et]
 samples=[]
 for i in range(13,26):
  y=E(i)
  if N(y).is_zero():continue
  a,b,c,d=eval(y);samples.append((y,(a*d-b*c)/N(y)))
  if len(samples)==6:break
 assert len(samples)==6;ret=L.ips(x,[e for e,z in samples[:3]],[z for e,z in samples[:3]]);assert ret==J and all(ret(e)==z for e,z in samples[3:])
def sixth(E,Y,fr,p,v,g,nd,hs,z,alA,alT,t,fu,ft,fy):
 x=Y.gen();L4=L.leg(g*z)[0];M=L.ord3(z,E(0))+[z**4/4-z**3+alT*L4];w=weights(E,Y,nd,M);return sum((a*h for a,h in zip(w,hs)),E(0))-alA*L4
def weights(E,Y,nd,M):
 x=Y.gen();ww=[]
 for i,e in enumerate(nd):
  f=L.prod(Y.one(),[(x-v)/(e-v) for j,v in enumerate(nd) if i!=j]);ww.append(sum((f[k]*M[k] for k in range(len(nd))),E(0)))
 assert all(sum((w*e**k for w,e in zip(ww,nd)),E(0))==M[k] for k in range(len(nd)));return ww
def direct(hook):
 for p,vs in CONTROL:
  for v,fr,re in itertools.product(vs,('star','arithmetic'),('star','arithmetic')):
   roots=sorted((int(e),int(a)) for e,a in monic4fr(p,v,fr).roots());assert len(roots)==3 and all(a==1 for e,a in roots)
   for s,a in roots:
    fibers(fr,re,p,v,s,hook=hook,compare=compare,physical=physical,fifth=fifth);print('independent Hankel diagonal, all eight ordinary moments, trial fifth and strict successor recovery',fr,re,p,v,s,flush=True)
