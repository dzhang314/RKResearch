from sympy import QQ,ZZ
from sympy.polys.rings import ring
R,r,z=ring('r,z',QQ)
o=R.one
F=[0,0,30*r,-60*r-20,30*r+45,-24*o]
def J(f): return [0]+[v*QQ(1,i+1) for i,v in enumerate(f)]
def X(f): return [0]+f
H=J(F)
T=[0,-o,20*z,-120*z**2,300*z**3,-330*z**4,132*z**5]
def det(A):
    if len(A)==1:return A[0][0]
    return sum((-1)**k*t*det([r[:k]+r[k+1:] for r in A[1:]]) for k,t in enumerate(A[0]) if t)
def M(P):
    return [sum(v*z**(7-i)*QQ(1,(i+j+1)*(i+j+2)) for i,v in enumerate(P)) for j in range(4)]
def read(P):
    return [sum(v*x**i for i,v in enumerate(P)) for x in (o,r,o/2)]

D,Z,U=ring('z,r',ZZ)
def clean(f,pair=False):
    a=f.clear_denoms()[1].set_ring(D)
    for t in [Z,U,U-1,2*U-1]+([Z-1,Z-U,2*Z-1] if pair else []):
        while a and not a.rem(t):a=a.exquo(t)
    return a.primitive()[1]

# Two commuting pairs
m=[M(h) for h in (H,X(H),J(H))]
h,j=[clean(det([read(q) for q in (p,H,T)])) for p in (F,X(F))]
minor=clean(det([row[1:] for row in m]))
g=h.resultant(j).gcd(h.resultant(minor)).primitive()[1]
assert g==g.ring.gens[0]**6
print('PASS: commuting pair',flush=True)

# One repeat, a=z here denotes the normalized clock, not the scale.
nodes=[o,r,o/2,z]
def col(P):return [sum(v*t**i for i,v in enumerate(P)) for t in nodes]
def der(j):return [t**j*(t-nodes[(k+1)%4])*(t-nodes[(k+2)%4])*(t-nodes[(k+3)%4]) for k,t in enumerate(nodes)]
L=[col(f) for f in (F,X(F),H)]+[der(2),der(3)]
from itertools import combinations
eq=[clean(det(list(cols)),True) for cols in combinations(L,4)]
g=eq[0].resultant(eq[1])
for h in eq[2:]:g=g.gcd(eq[0].resultant(h))
u=g.ring.gens[0]
q=18*u**3-39*u**2+25*u-3
w=196*u**4-672*u**3+713*u**2-147*u+7
assert g.primitive()[1]==u*q**2*w
assert w.factor_list()[1]==[(w,1)]

# Cubic exception
k=clean(det([read(f) for f in (F,X(F),H)])).drop(Z)
assert k==q or k==-q
W=clean(det([b[:2]+b[3:] for b in L[:3]]),True)
J0=clean(col(H)[3],True)
assert W.resultant(J0).gcd(q)==1
print('PASS: cubic',flush=True)

# Quartic place
from sympy import Poly,symbols
x=symbols('x')
p,t,a=37,34,14
assert not int(w(t))%p and int(w.diff(u)(t))%p
P=[Poly(sum(int(v)*x**i*t**j for (i,j),v in q.items()),x,modulus=p) for q in eq]
assert P[0].degree()==2
k=P[0]
for q in P[1:]:k=k.gcd(q)
assert k==Poly(x-a,x,modulus=p)
def ev(q):
    h=QQ(q(t,a))
    return int(h.numerator)*pow(int(h.denominator),-1,p)%p
V=[[ev(q) for q in row] for row in L[:3]]
U=[j*x**i for i,j in enumerate((-1,20,-120,300,-330,132))]
Y=[sum(h*y**(i+1) for i,h in enumerate(U)) for y in (1,t,(p+1)//2,a)]
A=Poly(det(V+[Y]),x,modulus=p)
assert A.degree()==5 and A.nth(0) and A.gcd(A.diff()).degree()==0
print('PASS: quartic')
