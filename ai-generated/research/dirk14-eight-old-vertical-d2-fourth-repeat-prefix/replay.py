"""Literal rational instance of the first nonflat fourth under true HP_j reads."""
from math import prod
from sympy import Poly, Rational as Q, expand, interpolate, symbols

t,y=symbols("t y")
z,w=Q(3,2),Q(3)
xs=[Q(0),Q(1),Q(2),z,w]
hs=[Q(0),Q(1,6),Q(1,3),Q(9,16),-Q(9,22)]
rows=[[Q(0)],[Q(1,2),Q(1,2)],[Q(1,2),Q(1),Q(1,2)],[z/2,Q(0),Q(0),z/2]]
T=[0*t,0*t,1+0*t,3*t/2,9*t*t/5+Q(3,5)*(t-1)*(t-z)/(2-z)]


def J(p,u):
    return sum(a*u**(i+1)/(i+1) for (i,),a in Poly(p,t).terms())


def K(p,u):
    return sum(a*T[j].subs(t,u) for (j,),a in Poly(p,t).terms())


def ip(x,a):
    return interpolate(list(zip(x,a)),t)


def dot(a,b):
    return sum(u*v for u,v in zip(a,b))


def row(v,h):
    taps=[]
    for x in xs:
        p=prod((t-u)/(x-u) for u in xs if u!=x)
        taps.append(expand(J(p,v)+h*K(p,v)))
    return taps


rows.append(row(w,hs[-1]))
T.append(ip(xs[1:], [(dot(rows[i],[x**5 for x in xs])-xs[i]**6/6)/hs[i] for i in range(1,5)]))
R=[]
for j,m in [(0,2),(1,3),(2,4)]:
    vals=[x**j*h for x,h in zip(xs,hs)]
    R.append(ip(xs[1:1+m],[dot(rows[i],vals)/hs[i] for i in range(1,1+m)]))
C=prod(t-x for x in xs)
assert J(C,w)==K(C,w)==0
L=[ip(xs,[h*x**j for x,h in zip(xs,hs)]) for j in range(3)]
assert all(J(p,w)==w**j*J(L[0],w) for j,p in enumerate(L))
a=row(w,-hs[-1])
d=J(L[0],w)/hs[-1]
a[-1]-=d
rows.append(a+[d])
xs.append(w)
hs.append(-hs[-1])
assert hs[-2]+hs[-1]==0 and hs[-2]!=hs[-1]
for i,a in enumerate(rows):
    assert len(a)==i+1
    for j,p in enumerate(T):
        assert dot(a,[x**j for x in xs])-xs[i]**(j+1)/(j+1)==hs[i]*p.subs(t,xs[i])
    for j,p in enumerate(R):
        assert dot(a,[h*x**j for x,h in zip(xs,hs)])==hs[i]*p.subs(t,xs[i])
print("Six literal rational reverse rows, with unequal opposite fourth-clock heights and all six scalar/three marked reads.")
