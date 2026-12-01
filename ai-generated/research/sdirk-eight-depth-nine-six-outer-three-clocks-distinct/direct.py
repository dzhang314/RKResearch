"""Literal original clock sections, alternative Legendre cofactor, bounded integral resultants, separate adjugates."""
from contact import *
import literal_fourth as lt
from flint import nmod_mpoly_ctx as MM
from sympy import prevprime
def lex(z):
 K=CZ.get(('s','p'));d={}
 while not z.is_zero():
  (i,j),a=next(iter(z.terms()));assert i>=j;d[i-j,j]=a;z-=a*(U+V)**(i-j)*(U*V)**j
 return pos(K.from_dict(d))
def lift(w,D0):
 m=w.degrees()[0];a={i:{}for i in range(m+1)}
 for(i,j,k),c in w.to_dict().items():a[i][j,k]=c
 z=T.constant(0)
 for i in range(m+1):z=z*D0+T.from_dict(a[i])
 return z
def conds():
 K=CZ.get(('g','u','v'));g,u,v=K.gens();sc=K.from_dict(lt.ld.literal());G,co,(hf,hr)=q.cical(g,u,v)
 def dat(s,i):
  b=1+2*s-s*s;return[(K.constant(1),K.constant(1)),(b,K.constant(1)),(-b*(4*s**3-12*s*s+3*s+2),4*s-b*(2-s))][i]
 for i,j in roles:
  x=g*(1+i*u);lg=70*x**4-140*x**3+90*x*x-20*x+1;n,d=dat(u,i);a,b=dat(v,j)
  raw=hf*co[2]*n*a+hr*co[0]*d*b*lg;den=2+i*U+j*V;pol=[realcut(lift(z,den),[den])for z in(sc,raw)]
  yield tuple(map(lex,pol))if i==j else tuple(pol)
def lift_norm(f,h):
 m,n=f.degrees()[1],h.degrees()[1];tm=lambda z:max(sum(k)for k in z.to_dict());cap=min(f.degrees()[0]*n+h.degrees()[0]*m,tm(f)*n+tm(h)*m-m*n);bits=lambda z:sum(abs(int(v))for v in z.to_dict().values()).bit_length();bound=bits(f)*n+bits(h)*m;coeff=[0]*(cap+1);mod=1;p=(1<<31)-1;num=0
 while mod<=1<<(bound+1):
  ctx=MM.get(('x','y'),p);fun=lambda z:ctx.from_dict({k:int(v)%p for k,v in z.to_dict().items()});a,b=map(fun,(f,h));assert(a.degrees()[1],b.degrees()[1])==(m,n);s=a.resultant(b,1).to_dict();iv=pow(mod,-1,p);assert all(i<=cap and not j for i,j in s)
  coeff=[v+mod*((int(s.get((i,0),0))-v)*iv%p)for i,v in enumerate(coeff)];mod*=p;num+=1;p=int(prevprime(p))
 z=pos(Z([v if 2*v<mod else v-mod for v in coeff]));print('independent centered integer projection cap',cap,'coefficient bound 2^'+str(bound),'CRT primes and product bits',num,mod.bit_length(),'actual degree',z.degree(),flush=True);return z
def at(q,x):
 d=q.to_dict();return Z([sum(c*x**i for(i,j),c in d.items()if j==k)for k in range(q.degrees()[1]+1)])
def run():
 ret=[]
 for (i,j),sites,(f,h)in zip(roles,places,conds()):
  n=lift_norm(f,h);z=Z([0,1]);X=(z-2)**12*(2*z*z-6*z+3)**3 if i!=j else z-4 if i==1 else Z([1]);main,r=divmod(n,X);assert r.is_zero()
  if i!=j:
   # The two split images of the small rational quadratic are not used to delete its leading-degree drop.
   # Work at its actual local degrees 57 and 15, freshly checked in the primary original number field.
   for p,k in((1009,76),(1019,189)):
    assert (2*k*k-6*k+3)%p==0;af,bf=[F([int(v%p)for v in at(t,k)],p)for t in(f,h)];assert af.degree()==57 and bf.degree()==15 and af.gcd(bf).is_one()
  rr=[]
  for p,a in sites:
   lc=F(list(map(int,main)),p);assert lc.degree()==main.degree()and not lc(a)and lc.derivative()(a);ef,eh=[F([int(v%p)for v in at(t,a)],p)for t in(f,h)]
   assert [ef.degree(),eh.degree()]==[f.degrees()[1],h.degrees()[1]];w=ef.gcd(eh);assert w.degree()==1;b=-int(w[0])*pow(int(w[1]),-1,p)%p
   s,pi=(a,b)if i==j else(a+b,a*b);K=ft.oldf.FF(p,1);G=pow(2+i*a if i==j else 2+i*a+j*b,-1,p);u=lt.phys(K,K(G),K(s),K(pi));assert not u.is_zero();rr.append([p,a,b]);print('literal alternate ordered fourth-stage wedge',i,j,p,'norm',int(u),flush=True)
  ret.append((dg(n),dg(main),rr))
 for r,(n,m,ss)in zip(json.loads((D/'controls.json').read_text()),ret):assert r['sha']==n and r['ms']==m and ss==[a[:3]for a in r['rows']]
if __name__=='__main__':run()
