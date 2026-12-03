"""Six two-variable and three univariate original integer Bézout identities."""
from math import factorial,gcd
from functools import reduce
from hashlib import sha256
from flint import fmpz_mpoly_ctx as MC,fmpz_poly as Z,fmpq_poly as Q
C=MC.get(('g','y'));g,y=C.gens()
words='N NN NNN CN NC CNN NCN NNC CCN CNC NCC'.split()
places={'E':['NN','NCN','NNC','NCC','NC','NC','N'],
 'C':['NN','CNN','NNC','CNC','NC','CN','N'],
 'L':['NN','CNN','NCN','CCN','CN','CN','N']}
def primitive(A):
 c=abs(reduce(gcd,[int(p.content())for p in A],0));assert c
 return [p//c for p in A],c
def head(z):return [2*g**2*z**2*(z-1),-2*g*z*(2*z-1)*(z-2),2*(z-1)**2*(z-2)]
def word(w,k):
 f=head(k);opp=head(y)
 for l in w:
  a=[C.constant(0)]*(len(f)+1)
  for i,p in enumerate(f):
   if l=='N':a[i]-=g*p;a[i+1]+=p
   else:a[i+1]+=(i+1)*p
  f=a
 original=sum(a*b*(40320//factorial(i+j+1)) for i,a in enumerate(f)for j,b in enumerate(opp))
 p,r=divmod(original,4);assert not r
 return p
def gate(d,a,b,cc,ic,ci,ii):return d*d*cc-d*(a*ic+b*ci)+a*b*ii
def coeffs(p):
 ds=p.to_dict()
 return [Z([ds.get((t,j),0) for t in range(p.degrees()[0]+1)])for j in range(p.degrees()[1]+1)]
def lift(ar):return C.from_dict({(k,j):int(z)for j,p in enumerate(ar)for k,z in enumerate(p)if z})
def spec(ar,t):return Z([p(t)for p in ar])
def interp(vals):
 cur=vals[:];a=Q();b=Q([1])
 for j in range(len(vals)):
  a+=cur[0]*b
  cur=[y-x for x,y in zip(cur,cur[1:])]
  if not any(cur):break
  b*=Q([-1-j,1]);b/=j+1
 assert a.denom()==1
 return a.numer()
def layout(k,tag):
 words0={w:word(w,k)for w in words}
 a=coeffs(words0['NNN']);b=coeffs(gate(*[words0[w] for w in places[tag]]))
 orig=lift(a).resultant(lift(b),1);p=coeffs(orig)[0];assert p.degree()==90
 rows=[]
 for i in range(1,116):
  x,y=spec(a,i),spec(b,i);assert x.degree()==3 and y.degree()==9 and x.resultant(y)==p(i)!=0
  h,l,r=Q(x).xgcd(Q(y));assert h==1
  l*=p(i);r*=p(i);assert l.denom()==r.denom()==1
  rows.append([int(l[j])for j in range(9)]+[int(r[j])for j in range(3)])
 v,sc=primitive([interp(list(v))for v in zip(*rows)]+[p])
 u,z,el=v[:9],v[9:12],v[12]
 assert lift(a)*lift(u)+lift(b)*lift(z)==lift([el]) and el*sc==p
 return {'m':a,'k':b,'u':u,'v':z,'res':el,'w':{n:coeffs(v)for n,v in words0.items()}}
def work():
 d={}
 for tag in places:
  p,q=d[tag,3],d[tag,4]=layout(3,tag),layout(4,tag)
  h=p['res']*p['m'][3];j=q['res']*q['m'][3]
  common=h.gcd(j);common//=common.content();assert common==Z([0]*18+[1])
  k,u,v=Q(h//common).xgcd(Q(j//common));assert k==1
  m=int(u.denom())*int(v.denom())//gcd(int(u.denom()),int(v.denom()))
  u,v=(m*u).numer(),(m*v).numer()
  assert h*u+j*v==m*common
  d[tag]={'left':u,'right':v,'goal':m*common,'scale':m}
  sums=[[tuple(map(int,p[n][i])) for i in range(len(p[n]))]for p in [p,q]for n in ['m','k','u','v']]
  print(tag,'sections 3 and 4: original padded resultant degree 90 in g, full cubic leading-coefficient guard gcd g^18;',
    'Bézout-term primitive identity bits',m.bit_length(),'joint archive',sha256(repr(sums).encode()).hexdigest())
 return d
if __name__=='__main__':work()
