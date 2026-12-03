"""Independent bare-Python replay of all true shifted words and both unlocalized cofactor identities."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from pathlib import Path
import json

def trim(p):
 p=list(p)
 while p and not p[-1]:p.pop()
 return tuple(p)
def c(n): return trim([n])
def add(p,q):
 return trim((p[j]if j<len(p)else 0)+(q[j]if j<len(q)else 0)for j in range(max(len(p),len(q))))
def sc(a,p):return trim(a*x for x in p)
def sub(p,q):return add(p,sc(-1,q))
def mul(p,q):
 a=[0]*(len(p)+len(q))
 for i,x in enumerate(p):
  for j,y in enumerate(q):a[i+j]+=x*y
 return trim(a)

one=(1,);g=(0,1);g2=mul(g,g);hop=('hop',g)
def m(z):return 'mark',z

@lru_cache(None)
def model(w,n):
 if not w:return (F(1,n),)
 (k,a),v=w[0],w[1:]
 return sub(sc(F(1,n)if k=='hop'else 1,model(v,n+1)),mul(a,model(v,n)))

def coeffs(t):
 beta=sub(add(g2,sc(2,mul(g,t))),mul(t,t))
 return mul(g2,sub(sc(3,t),sc(2,g))),sub(sc(4,mul(t,g2)),mul(beta,sub(sc(2,g),t)))
def marks(g1,t):
 return tuple(m(add(g1,sc(j,t)))for j in range(3))

def check(case):
 x,y=case['x'],case['y'];t,u=sc(x,g),sc(y,g);out=sub(one,g)
 f,Ff=coeffs(t);h,Hf=coeffs(u)
 fmark=(hop,m(add(g,t)));rmark=(m(sub(out,u)),hop);nn=(hop,hop)
 E=[[(f,fmark+(hop,)),(sc(-1,Ff),nn+(hop,))],[(one,marks(g,t))]]
 O=[[(sc(-1,h),(hop,)+rmark),(sc(-1,Hf),(hop,)+nn)],[(one,marks(out,sc(-1,u)))]]
 for field,mid in [('mass',()),('clock',(m(()),)),('hop',(hop,))]:
  for i,j in product(range(2),repeat=2):
   p=()
   for a,ef in E[j]:
    for b,orow in O[i]:p=add(p,mul(mul(a,b),model(ef+mid+orow,1)))
   assert sc(40320,p)==tuple(case[field][i][j]),(x,y,field,i,j)
 b,k,n=([[tuple(p)for p in row]for row in case[s]]for s in ('mass','clock','hop'))
 def det(a):return sub(mul(a[0][0],a[1][1]),mul(a[0][1],a[1][0]))
 def polar(a,t):
  return sub(sub(add(mul(a[0][0],t[1][1]),mul(t[0][0],a[1][1])),mul(a[0][1],t[1][0])),mul(t[0][1],a[1][0]))
 e=[det(n),polar(b,n),polar(k,n)]
 assert e==[tuple(z)for z in case['gates']] and [len(z)-1 for z in e]==[18,17,17]
 p,q=map(tuple, case['cofactors']);ex=case['power'];L=case['constant']
 assert L>0 and ex==6+x+y and all(a[:ex]==(0,)*ex for a in e)
 assert add(mul(p,e[0]),mul(q,e[1]))==(0,)*ex+(L,)
 norm=lambda z:sum(map(abs,z))
 hn=norm(n[0][0])*norm(n[1][1])+norm(n[0][1])*norm(n[1][0])
 bm=(norm(b[0][0])*norm(n[1][1])+norm(n[0][0])*norm(b[1][1])+
     norm(b[0][1])*norm(n[1][0])+norm(n[0][1])*norm(b[1][0]))
 assert norm(p)*hn+norm(q)*bm+L<case['packingBase']
 print(f'({x},{y}): 12 original 8!-scaled cells and all three gates matched; coefficientwise A det(T)+B polar(M,T) = {L} g^{ex}; full gcd g^{ex}')

if __name__=='__main__':
 cases=json.loads((Path(__file__).resolve().parent/'originals.json').read_text())
 assert [(q['x'],q['y'])for q in cases]==list(product((1,2),repeat=2))
 for case in cases:check(case)
