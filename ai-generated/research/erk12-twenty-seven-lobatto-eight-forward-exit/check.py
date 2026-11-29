"""Exact finite early/late compatibility for the seven-Lobatto moving eighth front row."""
from pathlib import Path
from itertools import permutations, combinations, product
from functools import lru_cache
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'erk12-twenty-two-real-lobatto'))
from build22 import K,H,J,Z,O,ev,intp,integral,mul,nodal,pad,minus,scale,plus,span,in_span,dt,reverse
xs=[Z,(O-J/33)/2,(O-H/33)/2,K(1,2),(O+H/33)/2,(O+J/33)/2,O]
ys=[O-x for x in xs]
ss=range(7); nz=tuple(range(1,6)); act=tuple(range(1,7)); end=6
w=[]
for i,x in enumerate(xs):
 n=nodal([p for j,p in enumerate(xs)if j!=i]); w.append(integral(n)/ev(n,x))
assert all(w)
assert all(sum((a*x**j for a,x in zip(w,xs)),Z)==K(1,j+1)for j in range(12))
from forward import GEN_BITS, NULL_BITS, validate
# All lists now are polynomials of the free forward clock d, unless explicitly named f.
gen=[[[Z]]+[list(map(K,v))for v in g]for g in GEN_BITS]
ls=[list(map(K,v))for v in NULL_BITS]
bad=nodal([Z,O,K(1,3),K(1,2)])
def trim(a):
 a=list(a)
 while a and not a[-1]:a.pop()
 return a
def add(a,b):return trim(plus(a,b))
def neg(a):return scale(a,-1)
def sub(a,b):return trim(minus(a,b))
def mm(a,b):return trim(mul(a,b)) if a and b else []
def monic(f):
 f=trim(f)
 return scale(f,O/f[-1]) if f else []
def rem(a,b):
 a=trim(a);b=trim(b)
 assert b
 while len(a)>=len(b):a=sub(a,[Z]*(len(a)-len(b))+scale(b,a[-1]/b[-1]))
 return a
def gc(a,b):
 a=monic(a);b=monic(b)
 while b:a,b=b,monic(rem(a,b))
 return a
def strip(f):
 f=monic(f)
 for a in (Z,O,K(1,3),K(1,2)):
  while len(f)>1 and not ev(f,a):
   b=[Z]*(len(f)-1);b[-1]=f[-1]
   for j in range(len(f)-3,-1,-1):b[j]=f[j+1]+a*b[j+1]
   assert not f[0]+a*b[0]
   f=b
 return f
def dotpol(a,b):
 s=[]
 for u,v in zip(a,b):s=add(s,scale(u,v))
 return s
def fi(h,x,integ=False):
 return dotpol(h,[x**(i+1)/K(i+1) if integ else x**i for i in range(6)])
V=[[fi(h,x)for h in gen]for x in xs]
J0=[[fi(h,x,True)for h in gen]for x in xs]
# d_i is the physical moment-null output after dividing by live lambda_i.
D=[[]for i in ss]
for i in act:
 f=nodal([Z]+[xs[j]for j in act if j!=i])
 D[i]=scale(dotpol(ls,f[1:]),1/(ev(f,xs[i])*w[i]))
assert all(D[i]for i in act)
def cardB(j,supp):
 f=mul(nodal([Z,O]),nodal([ys[i]for i in supp if i!=j]))
 return scale(f,1/ev(f,ys[j]))
def functional(f):
 return [dotpol([a[k]for a in J0],[w[i]*ev(f,ys[i])for i in ss])for k in range(3)]
def det2(a,b,i,j):return sub(mm(a[i],b[j]),mm(a[j],b[i]))
def det3(a,b,c):
 f=[]
 for i,j,k in [(0,1,2),(1,2,0),(2,0,1)]:f=add(f,mm(a[i],det2(b,c,j,k)))
 return f
@lru_cache(None)
def suffix(l,p,k):
 if l!=end and p!=end:
  supp=[i for i in nz if i!=l]
  C=functional(cardB(p,supp))
  r=[]
  for i in (0,1):r=gc(r,det2(C,V[l],i,2))
  return strip(r)
 if p==end:
  supp=[i for i in nz if i!=l]
 else:
  assert l==end
  supp=[i for i in nz if i!=p]
 C=functional(cardB(k,supp))
 return strip(det3(C,V[l],V[p]))
def sig(r):
 return [nodal([Z,Z,O,O]),nodal([Z,O,K(1,2),ys[r]])]
@lru_cache(None)
def prefix(a,b,r):
 V=sig(r);iv=lambda i:[ev(intp(f),ys[i])for f in V];v=lambda i:[ev(f,ys[i])for f in V]
 if a==end:
  # first endpoint has zero primitive and zero evaluation on V.
  # b is first nonzero site, necessarily D_b !=0, and endpoint's D_a=0.
  return strip(D[a])
 if b==end:
  # endpoint may receive from a, but its primitive I_0 is zero:
  # require D_b=0 OR the two-component primitive I_a is proportional to evaluation at a.
  I=iv(a); vv=v(a)
  return strip(D[b]) if I[0]*vv[1]!=I[1]*vv[0] else []
 Ia=iv(a);Ib=iv(b);E=v(a)
 gate=sub(scale(D[a],(Ib[0]*E[1]-Ib[1]*E[0])),scale(D[b],(Ia[0]*E[1]-Ia[1]*E[0])))
 return strip(gate)

def reverse_replay():
    for a,r in product(range(6),(1,2,4,5)):
        R,DR=reverse(ys[a],ys[r]);c=[sum(row,Z) for row in R]
        def A(v):return [dt(row,v) for row in R]
        def Y(v):return [y*p for y,p in zip(c,v)]
        def decode(v):return [dt(row,v)for row in DR]
        level=[([O]*6,[O])]
        for k in range(4):
            assert all(not any(minus(p,decode(v)))for v,p in level)
            level=[q for v,p in level for q in ((A(v),intp(p)),(Y(v),[Z]+p))]
        minors=[minus(p,decode(v))for v,p in level]
        assert len(span([pad(v,5)for v in minors]))==2
        assert all(in_span(f,[pad(v,5)for v in minors])for f in sig(r))
        extra=[minus(mul([O,-O],p),decode([x-y for x,y in zip(v,Y(v))]))for v,p in level]
        whole=span([pad(v,6)for v in minors+extra])
        assert len(whole)==4 and all(not ev(f,Z) and not ev(f,O) for f in whole)
    print('24 actual reverse banks: decoded through length three, actual V of dimension 2 and full joint B5 of dimension 4')

if __name__=='__main__':
 validate()
 reverse_replay()
 allterm={}
 for l,p,k in permutations(act,3):
  t=suffix(l,p,k)
  ident=(l,p) if l!=end and p!=end else (l,p,k)
  if ident not in allterm:allterm[ident]=t
 print('tail gates by degrees per case',flush=True)
 for ii in (0,1,2):
  gg={ident:len(f)-1 for ident,f in allterm.items() if (0 if end not in ident[:2] else (1 if ident[1]==end else 2))==ii}
  print(len(gg), {j:list(gg.values()).count(j)for j in sorted(set(gg.values()))},flush=True)
 counts={};surv=[]
 for o in permutations(act):
  l,p,k=o[-1],o[-2],o[-3];a,b=o[:2]
  f=suffix(l,p,k)
  for r in (1,2,4,5):
   g=gc(f,prefix(a,b,r))
   if len(g)!=1:surv.append((o,r,g))
   counts[len(g)-1]=counts.get(len(g)-1,0)+1
 print('prefix + tail joint polynomial gcd degrees',counts,flush=True)
 assert counts=={0:2880} and not surv
 print('all 2880 exact real chronology/reverse contexts excluded')
