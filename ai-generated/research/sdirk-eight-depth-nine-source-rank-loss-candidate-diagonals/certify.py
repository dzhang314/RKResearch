"""Six original irreducible diagonal factors, recovered from all 577 × 25 padded evaluation sites."""
from pathlib import Path
import hashlib,json,os,sys
from functools import reduce
from math import factorial
from flint import fmpz_mpoly_ctx as ZZ,fmpz_poly as Z,fmpz as I,nmod_poly as F
R=Path(__file__).resolve().parent;sys.path.insert(0,str(R.parent/'sdirk-eight-depth-nine-first-ratios-algebraically-dependent'));import algebra as source
def sha(f):return hashlib.sha256((';'.join(map(str,f))+';').encode()).hexdigest()
def primitive(x):return (x if x.leading_coefficient()>0 else -x)//x.content()
def polys():
 C=ZZ.get(('g','v','u'));g,v,u=C.gens();co,_=source.core(g,u,v);h=g**4*v**3*(v-1)**2*(v-2)*u**3*(u-1)**2*(u-2);Q=[]
 for q in co:
  div,rest=divmod(q,h);assert rest.is_zero();f=div%(u*u-2*u-1);d=(f//f.content()).to_dict();BB=ZZ.get(('g','v'));Q.append(tuple(BB.from_dict({(i,j):z for(i,j,w),z in d.items()if w==t})for t in (0,1)))
 assert [[a.degrees()for a in r]for r in Q]==[[(d,12)]*2 for d in [23,24,24,25]];return Q
def weights(n):
 den=factorial(n);ls=[]
 for i in range(n+1):
  a,b=1,0
  for j in range(n+1):
   if j!=i:a,b=b-j*a,a+(2-j)*b
  z=den//(factorial(i)*factorial(n-i)*(-1)**(n-i));ls.append((a*z,b*z))
 return ls,den
def padded(f,h,m=12,n=12):
 a=f.degree();b=h.degree()
 if a<0 or b<0 or (a<m and b<n):return 0
 return f.resultant(h)*(f.leading_coefficient()**(n-b)if a==m else (-1)**((m-a)*n)*h.leading_coefficient()**(m-a))
def setup(Q):
 def num(f):
  D=f.to_dict();return [Z([D.get((i,j),0)for i in range(f.degrees()[0]+1)])for j in range(13)]
 return [(num(a),num(b))for a,b in Q]
def fixed(C,ws,den,g):
 z=[(Z([f(g)for f in a]),Z([f(g)for f in b]))for a,b in C];k=[(0,0)]*3
 for i,(a,b)in enumerate(ws):
  rows=[x+y*i for x,y in z]
  for j,t in enumerate(rows[1:]):
   r=padded(rows[0],t);k[j]=(k[j][0]+a*r,k[j][1]+b*r)
 out=[(a//den,b//den)for a,b in k];assert all(a%den==0 and b%den==0 for a,b in k);return out
def interp(f,st):
 n=len(f)-1;aj=[]
 for k in range(n+1):
  q,r=divmod(f[0],I(factorial(k)));assert r==0;aj.append(q);f=[y-x for x,y in zip(f,f[1:])]
 x=Z([0,1]);a=Z([])
 for k in range(n,-1,-1):a=a*(x-(st+k))+aj[k]
 return a
def descend(f):
 q=Z([1,1]);x=Z([0,1]);out=[];counts=[];steps=0
 for sign in [1,-1]:
  pool=[(f if sign==1 else f(-x),0,1,1,0)];count=0
  while pool:
   a,A,B,C,D=pool.pop();zs=[n>0 for n in a if n];n=sum(b!=c for b,c in zip(zs,zs[1:]));steps+=1
   assert a[0]!=0 and a.degree()==f.degree()
   if not n:continue
   if n==1:
    assert a[0]*a.leading_coefficient()<0;out.append((sign,[A,B],[C,D]));count+=1;continue
   assert a(1)!=0
   def rev(y):return Z(list(reversed(list(y)+[0]*(f.degree()+1-len(y)))))
   pool.append((rev(rev(a)(q)),A,B,A+C,B+D));pool.append((a(q),A+C,B+D,C,D))
  counts.append(count)
 return dict(count=counts,nodes=steps,intervals=out)
def certify():
 C=setup(polys());w,den=weights(24);vals=[fixed(C,w,den,t)for t in range(-288,289)];rs=[];ds=[]
 for i in range(3):
  a,b=[interp([z[i][j]for z in vals],-288)for j in range(2)];ds.append([a.degree(),b.degree()]);rs.append(primitive(a*a+2*a*b-b*b))
 assert ds==[[478,478],[482,482],[496,496]];G=reduce(lambda x,y:x.gcd(y),rs);fac=G.factor()[1];assert [(a.degree(),e)for a,e in fac]==[(1,140),(6,1),(14,1),(84,1),(346,1),(6,2),(6,3)] and fac[0][0]==Z([0,1])
 assert G==reduce(lambda a,b:a*b,[f**int(e)for f,e in fac]);data=[]
 for f,e in fac[1:]:
  d=descend(f);data.append(dict(f=list(map(int,f)),multiplicity=int(e),**d));print('irreducible',f.degree(),'multiplicity',e,'positive and negative real roots',*d['count'],'exhaustive Descartes cells',d['nodes'])
 assert [z['count']for z in data]==[[k,0]for k in [6,10,44,114,6,6]];places=[]
 for p in [1249,1321,1361,1481,1529,1553,1601,1609,1657,1697,1721,1753,1777]:
  if not I(p).is_prime():continue
  fp=lambda f:F(list(map(int,f)),p);red=[fp(f)for f in rs];mu=fp(G);ys=[fp(r//G)for r in rs]
  if mu.degree()!=620 or any(a.degree()!=s.degree()for a,s in zip(red,rs)):continue
  ch=next(((t,ys[0].xgcd(ys[1]+t*ys[2]))for t in range(1,5)if ys[0].gcd(ys[1]+t*ys[2]).is_one()),None)
  if not ch:continue
  t,(one,a,b)=ch;enc=lambda z:list(map(int,z));places.append(dict(p=p,mu=enc(mu),norms=list(map(enc,red)),quot=list(map(enc,ys)),ell=t,V=enc(ys[1]+t*ys[2]),bez=[enc(a),enc(b)]))
  if len(places)==2:break
 assert len(places)==2;print('complete norm degrees',*[f.degree()for f in rs],'; gcd degree 620, strict squarefree degree 462; 186 positive disjoint algebraic roots; control primes',*[j['p']for j in places]);return dict(factors=data,fieldDegrees=ds,normSha=[sha(z)for z in rs],places=places)
if __name__=='__main__':
 d=certify();s=json.dumps(d,sort_keys=True,separators=(',',':'))+'\n';w=R/'controls.json'
 if os.environ.get('RK8_EMIT')=='1':w.write_text(s)
 else:assert w.read_text()==s
