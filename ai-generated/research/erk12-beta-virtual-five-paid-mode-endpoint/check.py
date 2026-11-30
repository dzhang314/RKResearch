"""Exact axes and suffix witnesses, plus the ordinary H endpoint constants."""
from pathlib import Path
import sys

root=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(root/'erk12-beta-virtual-five-paid-mode'))
from shifted9 import field,F,shifted9,HP,E,X0,QE,Q,V6,shape,size,ev,nod,dot
from head import solve,basis
import sympy as s

x=s.Symbol('x'); e=s.Rational(E); p=sum(s.Rational(q)*x**i for i,q in enumerate(HP))
q=s.Rational(1,42); w=s.Rational(QE)/(1-e)
assert p.subs(x,e)==s.Rational(5,1056) and p.subs(x,1)==s.Rational(1,66)
for j in (1,2):
    assert s.integrate(p**j,(x,0,1))==w*p.subs(x,e)**j+q*p.subs(x,1)**j
assert q*p.subs(x,1)==s.Rational(1,2772)
assert w*p.subs(x,e)/(q*p.subs(x,1))==s.Rational(16,5)
B=s.Matrix([[s.integrate(x**(1+i+j)*(x-e)*(1-x),(x,0,1))
             for j in range(6)]for i in range(4)])
assert B.rank()==4
for m in (5,6,7):
    u=s.Symbol('u')
    G=s.prod(x-i for i in range(2,2+m))
    Ga=(x-1)*G
    Qr=lambda A:s.div(A-A.subs(x,u),x-u,x)[0].expand()
    assert (Qr(Ga)-(x-1)*Qr(G)-G.subs(x,u)).expand()==0

K=type('Field',(),{'zero':F(0),'one':F(1)})
y=field()
A,b,c,h,theta,S,_,_,_,_=shifted9(y,F)
L=shape(A,V6)
M=[[F(L[t][i])for t in V6]for i in range(19)]
N=[[F(int(size(t)==j+1))for t in V6]for j in range(6)]
def lift(d,f):
    z=solve(M+N,d+f,K)
    assert [dot(r,z)for r in M+N]==d+f
unit=lambda i:[F(j==i)for j in range(19)]
rough=[unit(i)for i in range(1,6)]
for a in rough:lift(a,[F(0)]*6)
hs=[F(0)]*6+[F('-1/2'),F(-1),F('1/2')]+[F(0)]*10
ue=[F(j in (6,7,8))for j in range(19)]
lift(hs,[F(0)]*6);lift(ue,[F(k)/ev(HP,F(E))for k in HP])
lift(h,[F(0)]*6)
for j in (3,4,5):
    g=nod([c[0],c[9],c[10]]+c[11:11+j-3])
    d=[F(0)]*9+[ev(g,v)for v in c[9:]]
    f0=g+[F(0)]*(6-len(g))
    f=[a-b*ev(g,F(E))/ev(HP,F(E))for a,b in zip(f0,HP,strict=True)]
    lift(d,f)
    assert not any(d[:8+j]) and d[8+j]
    assert not ev(f,F(0)) and not ev(f,F(E))
t=((),)*4
f5=[v**4 for v in c]
bb=[(5*sum(v*f5[j]for j,v in enumerate(row)))**2 for row in A]
assert dot(theta,bb)
frame=[[v**j for v in c]for j in range(11)]+rough+[hs,ue,bb]
assert len(frame)==19 and len(basis(frame,[F(0)]*19,K))==19
print('Exact H endpoint constants 1/2772, 1/42, 16/5; signed moment rank four.')
print('Literal cubic: real through-six H, early slope/constant and rough units; all three true suffix inputs; full grade11 rank.')
