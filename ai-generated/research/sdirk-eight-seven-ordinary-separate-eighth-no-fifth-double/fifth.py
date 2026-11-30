"""True F/T primary at a doubled fifth; independently defined kernel-scale companion and exact full-split lift."""
import sys,itertools
from pathlib import Path
r=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(r/'sdirk-eight-seven-ordinary-separate-eighth-no-terminal-double'))
from terminal import *
from flint import fmpz,fmpz_poly
from math import factorial,lcm,gcd
from hashlib import sha256
@lru_cache(None)
def shape(fr):
 q,F,_,_=shapes(fr,4);ch,o=geometry(fr);A,B,m,ha,hb,H=o[:6];U=rr+1;s,y=ss,yy;E=rd((s-A)*(s-B));pp=[A,B,s,y,rr-uu,rr];gap=B-A;kap=1+2*uu-uu**2
 ms=msm(pp,U,2);ww=[]
 for j in range(6):
  a,b=msm([z for k,z in enumerate(pp) if k!=j],U,2);ww.append(rd(mul(ms[0],b)-mul(ms[1],a)))
 vp=[rd(mul(B-z,ha,ww[0])+mul(z-A,hb,ww[1])) for z in pp];assert rd(mul(E,U,F))==rd(mul(gap,H,ww[2])-vp[2])
 le=[leg(z,U) for z in pp];lv=[w[-1] for w in le];kv=[rd(sum(mul(c,U**(6-2*j),w[j],le[3][j]) for j,c in enumerate((1,12,180,2800)))) for w in le];J=rd(lv[0]*kv[1]-lv[1]*kv[0]);b0=rd(mul(ha,vp[0],kv[1])-mul(hb,vp[1],kv[0]));b1=rd(mul(lv[0],hb,vp[1])-mul(lv[1],ha,vp[0]));G=exactmon(exactmon(rd(mul(J,H,vp[2])-mul(b0,lv[2])-mul(b1,kv[2])),E,4),U,3)
 T=exactmon(rd(2*mul(vp[4],ww[5])-mul(kap,vp[5],ww[4])),U**2,3)
 def ell(M,x):return rd(mul(B-x,hb,M[0])+mul(x-A,ha,M[1]))
 def co(M):return rd(mul(gap,ha,hb,M[2])-mul(H,ell(M,s)))
 xs,ys=co(kv),-co(lv);bf=[rd(mul(xs,l)+mul(ys,k)) for l,k in zip(lv,kv)];S=exactmon(rd(2*mul(bf[4],ell(bf,pp[5]))-mul(kap,bf[5],ell(bf,pp[4]))),E**2,4)
 assert [z.degrees()[3:] for z in (q,F,G,T,S)]==[(4,2,2),(10,1,2),(19,4,5),(21,4,4),(20,4,6)];print('actual ninth/last singleton amplitude; fifth double; F,G,T,S paid E·U,E·U,U²,E²',fr,flush=True);return q,F,G,T,S
@lru_cache(None)
def src(law):
 fr='arithmetic' if law=='arithmetic' else 'star';q,F,G,T,S=shape(fr)
 if fr=='arithmetic':return q,F,G,T,S
 z=(3*ss-1)/2;q2=exactmon(q,yy-z,5);h=cz(q2,5,1);n=rd(-cz(q2,5,0)+h*ss);assert n.degrees()[4]==0
 f,g=h,n
 while g:f,g=g,divt(f,g)[1]
 assert f and f.degrees()[3]==0 and h*560==rr**4-16*rr**3+126*rr**2-536*rr+1001
 a,b=(z,iY) if law=='alternate' else (n-h*ss,h);ps=[subfrac(x,a,b) for x in (F,G,T,S)];assert [w.degrees()[3:5] for w in ps]==([(10,3),(19,9),(21,8),(20,10)] if law=='alternate' else [(18,3),(39,9),(37,8),(44,10)]);return None,*ps
def integer(z):
 d=z.to_dict();D=lcm(*(int(x.q)*2**e[0] for e,x in d.items()));a={(e[0],e[1],*e[3:]):int(x.p)*(D//(int(x.q)*2**e[0])) for e,x in d.items()};g=gcd(*map(abs,a.values()));a={e:x//g for e,x in a.items()};return a,Q(D,g),sum(abs(x)*2**i*6**j for (i,j,t,k,y),x in a.items())
def tri(z,w,u,p):
 R=nmod_mpoly_ctx.get(('t','s','y'),p);ds={}
 for (i,j,t,s,y),a in z.items():
  k=t,s,y;ds[k]=(ds.get(k,0)+a*w**i*u**j)%p
 return R.from_dict(ds)
def plane(z,p):
 d=z.to_dict();assert all(y==0 for t,s,y in d);return nmod_mpoly_ctx.get(('t','s'),p).from_dict({(t,s):a for (t,s,y),a in d.items()})
def cuts(p):
 w=nmod_poly([-2,0,1],p).roots();u=nmod_poly([2,-1,-4,1],p).roots()
 if len(w)==2 and len(u)==3 and all(e==1 for _,e in list(w)+list(u)):return tuple(sorted(int(a) for a,e in w)),tuple(sorted(int(a) for a,e in u))
def weights(nodes,p):
 X=nmod_poly([0,1],p);out=[]
 for j,x in enumerate(nodes):
  a=X**0
  for y in nodes:
   if y!=x:a*=X-y
  a=a/int(a(x));out.append([int(z) for z in a.coeffs()]+[0]*len(nodes))
 return out
def basis(W,U,H,p):
 a,b=weights(W,p),weights(U,p);R=[sum((a[x][i]*b[y][j]%p)*H[3*x+y] for x,y in itertools.product(range(2),range(3))) for i,j in itertools.product(range(2),range(3))]
 for x,w in enumerate(W):
  for y,u in enumerate(U):assert H[3*x+y]==sum((w**i*u**j%p)*R[3*i+j] for i,j in itertools.product(range(2),range(3)))
 return R
DEG={'alternate':(127,12,0,115),'cubic':(239,12,16,163),'arithmetic':(760,24,0,736)}
def calc(primary,law,p,w,u):
 zz=[tri(j,w,u,p) for j in primary]
 if law=='arithmetic':
  q,f,t=zz;assert [x.degrees()[2] for x in zz]==[2,2,4];a,b=[plane(q.resultant(z,2),p) for z in (f,t)];assert a.degrees()[1]==6 and b.degrees()[1]==16
 else:
  a,b=[plane(z,p) for z in zz];assert (a.degrees()[1],b.degrees()[1])==(3,8)
 return un(a.resultant(b,1),p)
@lru_cache(None)
def height(law):
 q,F,G,T,S=src(law);rrs=(q,F,T) if q is not None else (F,T);coef,cs,nn=zip(*(integer(z) for z in rrs))
 if q is not None:
  a,b,c=nn;f=factorial(4)*a**2*b**2;t=factorial(6)*a**4*c**2;bound=factorial(22)*f**16*t**6;scale=cs[0]**56*cs[1]**32*cs[2]**12;cap=796
 else:
  f,t=nn;bound=factorial(11)*f**8*t**3;scale=cs[0]**8*cs[1]**3;cap=143 if law=='alternate' else 255
 mod=1;coords=[[0]*(cap+1) for _ in range(6)];pr=1073741827;places=[]
 while mod<=2*bound:
  while not fmpz(pr).is_prime():pr+=2
  roots=cuts(pr)
  if roots:
   ws,us=roots;hh=[calc(coef,law,pr,w,u) for w in ws for u in us];assert max(z.degree() for z in hh)<=cap;values=basis(ws,us,hh,pr);inv=pow(mod,-1,pr)
   for a,b in zip(coords,values):
    ds=list(map(int,b.coeffs()));ds.extend([0]*(cap+1-len(ds)))
    for j,y in enumerate(ds):a[j]+=mod*((y-a[j])*inv%pr)
   mod*=pr;places.append(pr)
  pr+=2
 assert mod>2*bound;z=[fmpz_poly([k if 2*k<mod else k-mod for k in a]) for a in coords];assert max(abs(int(c)) for f in z for c in f.coeffs())<=bound
 X=fmpz_poly([0,1]);h=X**4-16*X**3+126*X**2-536*X+1001;full,e,j,paid=DEG[law];assert max(f.degree() for f in z)==full;pad=(X+1)**e*h**j
 ff=[]
 for f in z:
  v,r=divmod(f,pad);assert not r and v*pad==f;ff.append(v)
 assert max(f.degree() for f in ff)==paid
 print('original integral height',law,'cap/full/paid',cap,full,paid,'physical exponents U,h',e,j,'norm bound bits',bound.bit_length(),'modulus bits',mod.bit_length(),'full split primes',len(places),places[0],places[-1],sha256(repr(places).encode()).hexdigest(),flush=True)
 print('signed original coefficient and exact paid projection digest',law,sha256(repr([[list(map(int,f.coeffs())) for f in t] for t in (z,ff)]).encode()).hexdigest(),flush=True);return ff,scale
def mqp(x,p):return int(x.p)*pow(int(x.q),-1,p)%p
def verify(law,p,v,u,planes=None):
 assert 2*v*v%p==1 and (u**3-4*u*u-u+2)%p==0 and 4*v%p and (3*u*u-8*u-1)%p
 q,F,G,T,S=src(law);qq=[modxyz(z,p,v,u) for z in ((q,F,G,T,S) if q is not None else (F,G,T,S))]
 if q is not None:
  z,*ls=qq;ds=[plane(z.resultant(a,2),p) for a in ls];assert [a.degrees()[1] for a in ds]==[6,18,16,20] # attained nominal inner s grades
 else:ds=[plane(z,p) for z in qq]
 if planes is not None:assert ds==planes
 a,b,t,c=ds;aa=un(a.resultant(t,1),p);ff,sc=height(law);P=sum((2*v)**i*u**j*nmod_poly(list(map(int,ff[3*i+j].coeffs())),p) for i,j in itertools.product(range(2),range(3)));X=nmod_poly([0,1],p);h=X**4-16*X**3+126*X**2-536*X+1001;full,e,j,paid=DEG[law];assert aa.degree()==full and P.degree()==paid and mqp(sc,p) and aa*mqp(sc,p)==P*(X+1)**e*h**j
 B=un(a.resultant(b,1),p);C=un(a.resultant(c,1),p);H=B+C;assert P.gcd(B).degree()>0 and P.gcd(C).degree()>0 and P.gcd(H)==1
 print('terminal singleton pair and independent calibrated companion',law,p,v,u,'unit-leading paid θ degree',P.degree(),'two component grades',B.degree(),C.degree(),'combined',H.degree(),flush=True);return P,H
