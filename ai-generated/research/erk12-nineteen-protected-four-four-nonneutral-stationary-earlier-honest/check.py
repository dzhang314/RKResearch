from itertools import permutations,combinations
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/
        'erk12-nineteen-protected-four-four-neutral-complementary-paired-p-sixteen-complete'))
from polynomial import T,P0,ONE,ZERO,det3
from lobatto import K,roots,monic
def J(p):return P0([0]+[v/(i+1) for i,v in enumerate(p.c)])
def der(p):return P0([(i+1)*v for i,v in enumerate(p.c[1:])])
def evp(p,x):return p(x) if not isinstance(x,P0) else sum((v*x**i for i,v in enumerate(p.c)),ZERO)
def interp(xs,ys):
  r=ZERO
  for i,b in enumerate(xs):
    fact=P0(monic(x for j,x in enumerate(xs) if j!=i))
    r+=fact*(ys[i]/fact(b))
  return r
def compute(e,a,mu):
 t=a/2
 p=P0(monic(mu)); pt=p/p(t);Pa=pt(a)
 D3=pt-T**2/t**2*(2-T/t);D3=D3/D3.c[-1]
 H=evp(pt,T*t)-T**2*(2-T)
 psi=(-2-der(H)(K(2))/H(K(2)))/3
 kappa=K(1)/3+psi; lam=K(4)/3+kappa*Pa; tau=3*lam/4
 assert lam
 def htrace(F):
   return interp([*mu,a],[F(r)/D3(r) for r in mu]+[tau*F(a)/D3(a)])
 N=[];Hfs=[];Ht=[]
 for i in range(4):
   n=D3*T**i if i<3 else ZERO
   beta=n(a)/lam
   q0=n(K(0))/pt(K(0));qa=kappa*beta
   q=q0*(1-T/a)+qa*T/a+(T*(T-a) if i==3 else ZERO)
   ph=n-pt*q
   N.append(n);Hfs.append(htrace(J(ph)));Ht.append(J(ph)(e))
 D=T**2*(T-a)**2; H2=htrace(J(J(D)))
 h2=H2/H2.c[-1]; assert h2.degree()==3
 early=Hfs[0]
 for h in Hfs[1:]:early=early.gcd(h)
 def mm(f):return P0(f).div(h2)[1]
 def minors(row):return [mm(det3([[P0(r[i]) for i in j] for r in (Hfs,N,row)])) for j in combinations(range(4),3)]
 h9=h2
 for d in minors(Ht):h9=h9.gcd(d)
 raw5=[mm(z) for z in Hfs];N5=[mm(z) for z in N]
 h10=h2
 def minrow(j,coeff):
    return mm(det3([[r[i] for i in j] for r in (raw5,N5,coeff)]))
 qs=[]
 for j in combinations(range(4),3):
    hx=[minrow(j,[P0(h.c[i] if i<len(h) else 0) for h in Hfs]) for i in range(4)]
    q2=hx[3];q1=mm(hx[2]+T*q2);q0=mm(hx[1]+T*q1);assert not mm(hx[0]+T*q0)
    qs.append([q0,q1,q2])
 for f,g in combinations(qs,2):
    c,b,A=f;d,g1,B=g
    r=mm((A*d-c*B)**2-(A*g1-b*B)*(b*d-c*g1));h10=h10.gcd(r)
 return early.degree(),h9.degree(),h10.degree()

if __name__=='__main__':
 for ie,ia in permutations(range(5),2):
  e,a=roots[ie],roots[ia];mu=[z for z in roots if z!=e and z!=a]
  z=compute(e,a,mu);assert z==(0,0,0)
  print(f'earlier {ie}, later {ia}: no canonical 8; no honest 10; no fresh canonical 10.')
