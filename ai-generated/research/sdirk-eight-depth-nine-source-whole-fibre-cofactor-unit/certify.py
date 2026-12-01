"""Exact common-cofactor projection, four genuinely additional factors, and all field orientations."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from functools import reduce
from flint import fmpz_poly as Z,fmpq_poly as Q,nmod_poly as F
import json,os,sys
if hasattr(sys,"set_int_max_str_digits"):sys.set_int_max_str_digits(0)
R=Path(__file__).resolve().parent;D=R.parent/'sdirk-eight-depth-nine-source-previous-186-all-ranks-impossible';sys.path.insert(0,str(D));import basefield as b;from incidence import src_checks
old=b.fiber;prev=b.prev
def seq(q,ss):
 weights,den=prev.weights(30);deg=12*42+18*23;st=-deg//2;vs=[]
 for g in range(st,st+deg+1):
  (qa,qb),(sa,sb)=[tuple(Z([f(g)for f in k])for k in u)for u in (q,ss)];a=c=0
  for t,(i,j)in enumerate(weights):
   r=prev.padded(qa+t*qb,sa+t*sb,m=12,n=18);a+=i*r;c+=j*r
  assert a%den==c%den==0;vs.append((a//den,c//den))
 return [prev.interp([v[j]for v in vs],st)for j in [0,1]]
def run():
 q=[old.coeffs(x)for x in prev.polys()[0]];_,ss=b.shape();a,bb=seq(q,ss);assert [a.degree(),bb.degree()]==[804,804];N=prev.primitive(a*a+2*a*bb-bb*bb);fac=N.factor()[1];assert [(w.degree(),e)for w,e in fac]==[(1,168),(6,1),(84,1),(108,1),(144,1),(180,1),(6,2),(14,2),(84,2),(346,2),(6,3)] and fac[0][0]==Z([0,1]);ofs=old.factors();adds=[f for f,e in fac if f.degree()>1 and f not in ofs];assert len(adds)==4 and all(f in [x for x,e in fac]for f in ofs)
 primitive=a.content().gcd(bb.content());sa=a//primitive;sb=bb//primitive;fields=[];jobs=[];ps=[[84,803],[234,922],[751,787],[680,625]]
 for i,(f,gs)in enumerate(zip(adds,ps)):
  ode=prev.descend(f);assert f.gcd(sb).degree()==0 and (sa*sa+2*sa*sb-sb*sb)%f==0;fields.append(dict(f=list(map(int,f)),**ode));ph=[]
  for p,g in zip([1009,1031],gs):
   fp=F(list(map(int,f)),p);assert fp.degree()==f.degree() and int(fp(g))==0 and int(fp.derivative()(g))!=0 ;aden=int(F(list(map(int,sb)),p)(g));assert aden;ux=-int(F(list(map(int,sa)),p)(g))*pow(aden,-1,p)%p;V=F([0,1],p);us=sorted(int(y)for y,e in F([-1,-2,1],p).roots()if e==1);rs=[]
   assert len(us)==2 and ux in us
   for u in us:
    S,M,_,_=src_checks(p,g,u,V);S=S*pow(int(S.leading_coefficient()),-1,p);assert S.degree()==18
    T,_=old.s.core(g,u,V);h=g**4*u**3*(u-1)**2*(u-2)*V**3*(V-1)**2*(V-2);q0,rr=divmod(T[0],h);assert rr.is_zero() and q0.degree()==12;rem=[m%S for m in M];G=reduce(lambda r,c:r.gcd(c),[S]+rem);H=S.gcd(q0)
    assert G==H and G.degree()==(1 if u==ux else 0)and S.gcd(G**2)==G
    r=dict(u=u,S=list(map(int,S)),rows=[list(map(int,m))for m in M],G=list(map(int,G)),q0=list(map(int,q0)));qs=S//G;qr=[m//G for m in rem]
    ell,c,bez=next((l,L,L.xgcd(qs))for l in range(1,100)if (L:=sum((l**i*x for i,x in enumerate(qr)),F([],p))).gcd(qs).is_one())
    r.update(ell=ell,win=list(map(int,c)),a=list(map(int,bez[1])),b=list(map(int,bez[2])));rs.append(r)
   ph.append(dict(p=p,g=g,parts=rs))
  print('additional irreducible',f.degree(),'positive/negative real roots',ode['count'],'simple common cofactor root on the exact orientation and empty opposite incidence at',gs);jobs.append(dict(k=i,places=ph))
 assert [sum(w['count'])for w in fields]==[38,32,42,52]
 image=[]
 for p in [1873,1889,1913,1993,2017,2081]:
  if not __import__('flint').fmpz(p).is_prime()or p%8 not in(1,7):continue
  t=F(list(map(int,N)),p)
  if t.degree()==1608:image.append(dict(p=p,N=list(map(int,t))))
  if len(image)==2:break
 assert len(image)==2;print('original quadratic-coordinate resultant degrees 804,804; full norm degree 1608 and strict squarefree degree 978; six previous and four additional factors; control primes',*[w['p']for w in image]);return dict(normSha=prev.sha(N),fieldSha=[prev.sha(a),prev.sha(bb)],images=image,factors=fields,phases=jobs)
if __name__=='__main__':
 d=run();xs=json.dumps(d,sort_keys=True,separators=(',',':'))+'\n';p=R/'controls.json'
 if os.getenv('RK8_EMIT')=='1':p.write_text(xs)
 else:assert p.read_text()==xs
