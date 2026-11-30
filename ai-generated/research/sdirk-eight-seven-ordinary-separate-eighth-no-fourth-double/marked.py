"""Marked early double, fifth slope left un-inverted; new exact inner grade and original projection lifts."""
import sys,itertools
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sdirk-eight-seven-ordinary-separate-eighth-no-fifth-double'))
from fifth import *
@lru_cache(None)
def marked(fr,i):
 assert i in (0,1,2);ch,o=geometry(fr);A,B,m,ha,hb,H=o[:6];U=1+rr;s,y=ss,yy;pp=[A,B,s,y,rr-uu,rr];q=ti(ch[4],U,s,y);ea,pa=[ti(z,U,s,y) for z in (ch[0],ch[2])];E3=rd((y-A)*(y-B)*(y-s));num=rd(mul(ea,Az(H,4,y))-mul(E3,pa));h=[ha,hb,H];a,b=[j for j in range(3) if j!=i];p,z=pp[a],pp[b];g=z-p;kap=1+2*uu-uu**2
 ms=msm(pp,U,2);ww=[]
 for j in range(6):
  x,y1=msm([x for k,x in enumerate(pp) if k!=j],U,2);ww.append(rd(mul(ms[0],y1)-mul(ms[1],x)))
 vp=[rd(mul(z-x,h[a],ww[a])+mul(x-p,h[b],ww[b])) for x in pp];le=[leg(x,U) for x in pp];lv=[w[-1] for w in le];kv=[rd(sum(mul(c,U**(6-2*j),w[j],le[i][j]) for j,c in enumerate((1,12,180,2800)))) for w in le];J=rd(lv[a]*kv[b]-lv[b]*kv[a]);b0=rd(mul(h[a],vp[a],kv[b])-mul(h[b],vp[b],kv[a]));b1=rd(mul(lv[a],h[b],vp[b])-mul(lv[b],h[a],vp[a]));bf=rd(mul(b0,lv[4])+mul(b1,kv[4]))
 F=rd(mul(g,num,ww[3])-mul(ea,vp[3]));T=rd(2*mul(vp[4],ww[5])-mul(kap,vp[5],ww[4]));C=rd(mul(g,bf,ww[4])-mul(J,vp[4],vp[4]))
 def line(M,x):return rd(mul(z-x,h[b],M[a])+mul(x-p,h[a],M[b]))
 def ek(M):return rd(mul(g,h[a],h[b],ea,M[3])-mul(num,line(M,pp[3])))
 x0,x1=ek(kv),-ek(lv);sh=[rd(mul(x0,l)+mul(x1,k)) for l,k in zip(lv,kv)];S=rd(2*mul(sh[4],line(sh,pp[5]))-mul(kap,sh[5],line(sh,pp[4])))
 D=rd((yy-p)*(yy-z));F=exactmon(F,D,5);S=exactmon(S,D**2,5)
 if b==2:
  F=exactmon(F,g,4);T=exactmon(T,g,4);S=exactmon(S,g**3,4);C=exactmon(C,rd(g**3*(ss-pp[4])),4);C=exactmon(C,pp[4]-p,3)
 else:C=exactmon(C,rd((pp[4]-p)*(pp[4]-z)),3)
 F=exactmon(F,U,3);T=exactmon(T,U**2,3);C=exactmon(C,U**2,3)
 expected=[(4,2,2),(14,5 if i==2 else 4,2),(21,4,4),(28,12 if i==2 else 13,6),(29,7 if i==2 else 6,4)];assert [w.degrees()[3:] for w in (q,F,T,S,C)]==expected;print('true fifth slope and marked singleton equations Q,F,T,S,C',fr,i+2,expected,flush=True);return q,F,T,S,C
@lru_cache(None)
def sets(law,i):
 fr='arithmetic' if law=='arithmetic' else 'star';q,F,T,S,C=marked(fr,i)
 if fr=='arithmetic':return q,F,T,S,C
 z=(3*ss-1)/2;f=exactmon(q,yy-z,5);h=cz(f,5,1);n=rd(-cz(f,5,0)+h*ss);assert n.degrees()[4]==0 and h*560==rr**4-16*rr**3+126*rr**2-536*rr+1001;aa,bb=h,n
 while bb:aa,bb=bb,divt(aa,bb)[1]
 assert aa and aa.degrees()[3]==0;a,b=(z,iY) if law=='alternate' else (n-h*ss,h);ls=[subfrac(v,a,b) for v in (F,T,S,C)];return None,*ls
def primes():
 p=1073741827
 while True:
  if fmpz(p).is_prime():
   c=cuts(p)
   if c:yield p,c
  p+=2
@lru_cache(None)
def inner(i):
 raw=sets('arithmetic',i);co,x,n=zip(*(integer(z) for z in raw));expected_y=[z.degrees()[5] for z in raw];bounds=[factorial(k+2)*n[0]**k*e**2 for k,e in zip(expected_y[1:],n[1:])];m=1;src=[];dims=[[0,0] for _ in range(4)]
 for p,rs in primes():
  for w,u in itertools.product(*rs):
   q,*zz=[tri(z,w,u,p) for z in co];assert [z.degrees()[2] for z in (q,*zz)]==expected_y
   for j,z in enumerate(zz):
    a=q.resultant(z,2);d=a.degrees()[:2]
    for k in range(2):dims[j][k]=max(dims[j][k],d[k])
  src.append(p);m*=p
  if m>2*max(bounds):break
 assert m>2*max(bounds);print('exact original inner (theta,s) grades via all six conjugates, bounds and modulus bits',i+2,dims,[z.bit_length() for z in bounds],m.bit_length(),len(src),flush=True);return tuple(tuple(a) for a in dims)
DEGS4={'alternate':(222,12,0,210),'cubic':(382,12,20,290),'arithmetic':(1274,48,0,1226)}
@lru_cache(None)
def liftmarked(law,i=2,expected=None):
 q,F,T,S,C=sets(law,i);zz=(q,F,T) if q is not None else (F,T);co,cs,n=zip(*(integer(z) for z in zz))
 if q is not None:
  (af,bf),(at,bt),*_=inner(i);x,y=[factorial(2+k)*n[0]**k*d**2 for k,d in zip((2,4),n[1:])];rs=(bf,bt);cap=af*bt+at*bf;bound=factorial(bf+bt)*x**bt*y**bf;scale=cs[0]**(2*bt+4*bf)*cs[1]**(2*bt)*cs[2]**(2*bf)
 else:
  af,bf=F.degrees()[3:5];at,bt=T.degrees()[3:5];rs=(bf,bt);cap=af*bt+at*bf;bound=factorial(bf+bt)*n[0]**bt*n[1]**bf;scale=cs[0]**bt*cs[1]**bf
 def sample(p,w,u):
  z=[tri(a,w,u,p) for a in co]
  if q is not None:
   a,*b=z;assert [j.degrees()[2] for j in z]==[2,2,4];f,t=[plane(a.resultant(j,2),p) for j in b]
  else:f,t=[plane(a,p) for a in z]
  assert (f.degrees()[1],t.degrees()[1])==rs;return un(f.resultant(t,1),p)
 mod=1;coords=[[0]*(cap+1) for _ in range(6)];places=[]
 for pr,(ws,us) in primes():
  vals=basis(ws,us,[sample(pr,w,u) for w in ws for u in us],pr);inv=pow(mod,-1,pr)
  for a,z in zip(coords,vals):
   assert z.degree()<=cap;b=list(map(int,z.coeffs()));b.extend([0]*(cap+1-len(b)))
   for j,c in enumerate(b):a[j]+=mod*((c-a[j])*inv%pr)
  places.append(pr);mod*=pr
  if mod>2*bound:break
 assert mod>2*bound;z=[fmpz_poly([c if 2*c<mod else c-mod for c in a]) for a in coords];assert max(abs(int(c)) for f in z for c in f.coeffs())<=bound;X=fmpz_poly([0,1]);h=X**4-16*X**3+126*X**2-536*X+1001
 full,e,j,paid=expected if expected is not None else DEGS4[law];pad=(X+1)**e*h**j;assert max(f.degree() for f in z)==full;out=[]
 for f in z:
  g,r=divmod(f,pad);assert not r and g*pad==f;out.append(g)
 assert max(g.degree() for g in out)==paid;print('entire original marked projection and paid degree',i+2,law,cap,full,paid,'earned U,h powers',e,j,'bound/modulus bits',bound.bit_length(),mod.bit_length(),'full split primes',len(places),places[0],places[-1],sha256(repr(places).encode()).hexdigest(),flush=True);print('full and genuinely paid integral coordinate digest',i+2,law,sha256(repr([[list(map(int,x.coeffs())) for x in v] for v in (z,out)]).encode()).hexdigest(),flush=True);return out,scale
def verify4(law,p,v,u,planes=None,i=2,expected=None):
 assert 2*v*v%p==1 and (u**3-4*u*u-u+2)%p==0 and 4*v%p and (3*u*u-8*u-1)%p;q,F,T,S,C=sets(law,i);z=[modxyz(a,p,v,u) for a in ((q,F,T,S,C) if q is not None else (F,T,S,C))]
 if q is not None:
  a,*b=z;assert [x.degrees()[2] for x in z]==[2,2,4,6,4];ls=[plane(a.resultant(x,2),p) for x in b];assert tuple(x.degrees() for x in ls)==inner(i)
 else:ls=[plane(a,p) for a in z];assert [x.degrees() for x in ls]==[a.degrees()[3:5] for a in (F,T,S,C)]
 if planes is not None:assert ls==planes
 f,t,s,c=ls;Praw=un(f.resultant(t,1),p);jr=un(f.resultant(c,1),p);js=un(t.resultant(s,1),p);ff,sc=liftmarked(law,i,expected);p0=sum((2*v)**a*u**b*nmod_poly(list(map(int,ff[3*a+b].coeffs())),p) for a,b in itertools.product(range(2),range(3)));full,e,j,paid=expected if expected is not None else DEGS4[law];X=nmod_poly([0,1],p);h=X**4-16*X**3+126*X**2-536*X+1001
 assert mqp(sc,p) and Praw*mqp(sc,p)==p0*(X+1)**e*h**j and Praw.degree()==full and p0.degree()==paid
 # A small integral linear combination avoids immaterial coincident values in an unrelated factor.
 mult=next(a for a in range(1,32) if p0.gcd(jr+a*js)==1);z=(jr+mult*js)%p0;assert z.gcd(p0)==1;print('lifted marked height and nonvanishing modular Bezout companion',i+2,law,p,v,u,paid,'companion grades, multiplier, remainder',jr.degree(),js.degree(),mult,z.degree(),flush=True);return p0,z,mult
