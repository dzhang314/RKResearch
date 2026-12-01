"""A literal rational new two-rough dense-five head, and true rooted ranks."""
import sympy as S
from functools import lru_cache
from math import prod
from pathlib import Path
from runpy import run_path
B=run_path(str(Path(__file__).with_name("early_rough.py")))
A,c,C,d,f,u,w,k,T,F0=[B[z]for z in ('R','c','C','d','f','u','w','k','T','F0')]
Q=S.Rational
sub={u:3,w:4,T:5};K=S.solve(F0.subs(sub),k)[0]; assert K==Q(40,17)
sub[k]=K
c,d,f=(v.subs(sub) for v in (c,d,f))
p0,p1,p2,p3,p4=[B['card'](v).subs(sub) for v in (0,1,2,u,w)]
b=S.Matrix([[p0,0,p1,p2,0,p3,p4]])
b[0,4]=-S.cancel((b*f)[0]/f[4])
b[0,1]=-b[0,4]
assert [sum(b[i]*c[i]**j for i in range(7))for j in range(5)]==[Q(5)**(j+1)/(j+1)for j in range(5)]
assert b*d==b*f==b*S.diag(*c)*f==S.zeros(1,1)
L=S.zeros(8)
L[:7,:7]=A.subs(sub)
L[7,:7]=b
L=L/5
cs=L*S.ones(8,1)
D=L*cs-cs.applyfunc(lambda x:x*x)/2
F=L*D
M=S.Matrix.hstack(*[cs.applyfunc(lambda a:a**n)for n in range(5)],D,F,S.diag(*cs)*F)
assert M.det()!=0
P=M.inv()[:5,:]
assert S.Matrix([[Q(1,i+1)for i in range(5)]])*P==L[7,:]
assert S.ones(1,5)*P==S.eye(8)[7,:]
@lru_cache(None)
def graft(t):
 return frozenset([tuple(sorted((*t,())))]+[tuple(sorted((*t[:i],v,*t[i+1:]))) for i,u in enumerate(t) for v in graft(u)])
@lru_cache(None)
def size(t):return 1+sum(map(size,t))
@lru_cache(None)
def fact(t):return size(t)*prod(map(fact,t))
@lru_cache(None)
def phi(t):
 x=S.ones(8,1)
 for u in t:
  x=x.multiply_elementwise(L*phi(u))
 return x
tre=[set(),{()}]
for _ in range(2,7):tre.append({b for a in tre[-1]for b in graft(a)})
for n in range(1,6):
 for tr in tre[n]:
  assert P*phi(tr)==Q(n,fact(tr))*S.eye(5)[:,n-1]
hs=[(-P*phi(tr)).col_join(S.Matrix([Q(6,fact(tr))])) for tr in tre[6]]
assert len(hs)==20 and all(not h[0] and not sum(h)for h in hs)
assert S.Matrix.hstack(*hs).rank()==4
print('literal positive real dense-five (8), all 17 genuine rooted derivatives; actual size-six rank 4')
print('literal frame determinant:',M.det())
print('rows:',[[str(L[i,j])for j in range(i)]for i in range(8)])
