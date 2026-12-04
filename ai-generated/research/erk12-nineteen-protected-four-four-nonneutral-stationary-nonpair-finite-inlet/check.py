from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/
       'erk12-nineteen-protected-four-four-neutral-complementary-paired-p-sixteen-complete'))
from itertools import permutations
from lobatto import K,roots,monic
from polynomial import T,P0,ONE,ZERO
from flint import ctx,arb
from lobatto import mod,ev
ctx.prec=256
places=mod.complex_roots();place,=[b.real for b,e in places if b.imag.is_zero() and b.real>arb(17)/10 and b.real<arb(18)/10]
def sgn(b):
 if not b:return 0
 r=ev([arb(k) for k in b.w.coeffs()],place)
 assert r>0 or r<0
 return 1 if r>0 else -1
def realcount(f):
 def variations(s):return sum(x!=y for x,y in zip(s,s[1:]))
 L=[f,P0([(i+1)*s for i,s in enumerate(f.c[1:])])]
 while L[-1]:
  L.append(-L[-2].div(L[-1])[1])
 L.pop();assert L[-1].degree()==0
 d=[sgn(g.c[-1]) for g in L];n=[(-1)**g.degree()*s for g,s in zip(L,d)]
 return variations(n)-variations(d)
def hgate(p,e,a):
  t=a/2;scale=-p(a)/4;H=P0([z*t**i for i,z in enumerate(p.c)])/scale-T**2*(2-T)
  assert H.degree()==3 and all(H(K(v)) for v in [0,1,2])
  h=realcount(H);A=h*(h-1)
  t=a;b4=p(2*a)+4*p(a);assert b4
  H=P0([z*t**i for i,z in enumerate(p.c)])/p(t)-T**2*(2-T)
  H,r=H.div(T-1);assert not r
  assert H.degree()==2 and all(H(K(v)) for v in [0,1,2])
  h=realcount(H);B=h*(h-1)
  eq=p(a)*T**3-p*a**2*(2*T-a)
  G,r=eq.div(T-a);assert not r
  assert G.degree()==3 and G(K(0)) and G(a) and G(a/2)
  p2=P0([2**i*z for i,z in enumerate(p.c)])
  assert G.gcd(p2+4*p)==ONE and G.gcd(p*p2)==ONE
  assert G.gcd(p+T**3)==ONE
  # third physical harmonic root X=z by product of roots in p(X)-p(t)X^2/t^2(2-X/t)
  n=-p.c[0]*T**2;d=a*(T**3+p)
  assert G.gcd(n*d*(n-d*a)*(n-d*T)*(n-d*2*T))==ONE
  g=realcount(G);C=3*g
  return A,B,C
if __name__=='__main__':
 rr=sorted(roots,key=lambda z:float(ev([arb(k) for k in z.w.coeffs()],place)))
 tot=[0]*3
 for ie,ia in permutations(range(5),2):
    e,a=rr[ie],rr[ia];p=P0(monic(z for z in rr if z!=e and z!=a))
    counts=hgate(p,e,a);tot=[b+c for b,c in zip(tot,counts)]
    print(ie+1,ia+1,counts,flush=True)
 assert tot==[60,34,132]
 print('PASS:',tot,sum(tot),'necessary real first-seven shapes up to the nonzero c2; not whole methods.')
