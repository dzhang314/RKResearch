"""Construct a real strict-lower-triangular width-16 Beta3 inlet of grade nine.

This is not an ordinary order-12 Runge--Kutta method. The exact coefficient
field is a real specialization of a quartic rational quotient. The root
conditions are checked in both original and normalized rooted-tree recursions.
"""
from pathlib import Path
from os import environ
from hashlib import sha256
from functools import cache
from math import prod
import importlib.util
from flint import fmpq as Q,fmpq_mat as QM,fmpq_poly as PP
src=Path(environ.get('RK_RESEARCH_DIR','/tmp/rk-moving/ai-generated/research'))/'erk12-early-live-e-two-mode-inlet'/'verify.py'
assert sha256(src.read_bytes()).hexdigest()=='0abf16f1bf2431008329b7adb77d30af5e9d82f69b4dad4be9f336a4c4edfd42'
sp=importlib.util.spec_from_file_location('old_exact',src)
P=importlib.util.module_from_spec(sp)
sp.loader.exec_module(P);Algebra=P.A;P.A=Q
Z=Q(0);O=Q(1)
def lin(a,b):return [u+v for u,v in zip(a,b,strict=True)]
def scale(a,x):return [x*u for u in a]
def diff(a,b):return [u-v for u,v in zip(a,b,strict=True)]
def col_as_arr(M):return [M[i,0]for i in range(M.nrows())]
def fun(q,m):return P.fun(q,m)
def add(M,q,p):
    return M+[scale(diff(p,P.adj(M,q[:-1])),1/q[-1])]
def step(M,r,s,k,x):
    q=[((1-x)*u-(k+1)*v)/(c-x)for c,u,v in zip(P.clocks(M),r,s,strict=True)]
    return q+[P.beta(0,k)-sum(q,Z)]
def grow_layers(k):
    while len(P.layers)<k:P.layers.append({v for u in P.layers[-1]for v in P.graft(u)})
def linsols(H,tar):
    m,n=H.nrows(),H.ncols()
    U,j=QM([[H[i,t]for t in range(n)]+[tar[i]]for i in range(m)]).rref()
    V=[Z]*n; piv=[]
    for i in range(j):
        p=next(k for k in range(n+1)if U[i,k]!=0)
        if p==n:return None,[]
        piv.append(p);V[p]=U[i,n]
    K=[]
    for j in range(n):
        if j in piv:continue
        u=[Z]*n;u[j]=O
        for i,p in enumerate(piv):u[p]=-U[i,j]
        K.append(u)
    return V,K
def padd(a,b):return lin(P.pad(a,max(len(a),len(b))),P.pad(b,max(len(a),len(b))))
def Xp(a,n=1):return [Z]*n+a


def low_tape(w):
    k=w*w*(w-2)/12
    A6=P.old6(w)[:5]+[[w*(2*w*w-9*w+12)/12,Z,-w*w*(w-3)/3,(-12*k+2*w**3-3*w*w)/12,k]]
    F,U=P.engine(A6)
    T4=[t for S in P.layers[:4]for t in sorted(S)]
    pivot=[]
    for t in T4:
        if QM([F(v)for v in pivot+[t]]).rank()>len(pivot):pivot.append(t)
    assert len(pivot)==6
    mat=QM([F(v)for v in pivot])
    B=mat.solve(QM([[Q(1,k0)if P.size(t)==k0 else Z for k0 in range(1,5)] for t in pivot]))
    pol=[ [Z]+list(row) for row in B.tolist()]
    for t in T4:
        coeff=[P.dot(F(t),[r[k0]for r in pol])for k0 in range(5)]
        assert coeff==[Q(1,k0) if k0==P.size(t) else Z for k0 in range(5)]
    assert all(U(t)[5]==w**n for n,S in enumerate(P.layers[:3],1)for t in S)
    d6=-w*w*(w-2)**2
    assert all(U(t)[5]-w**4==d6 for t in P.layers[3])
    return A6,pol,d6
class Mat:
    def __init__(self,a):
        self.a=[list(v)for v in a]
        self.m=len(self.a);self.n=len(self.a[0])if self.m else 0
        assert all(len(row)==self.n for row in self.a)
    def nrows(self):return self.m
    def ncols(self):return self.n
    def __getitem__(self,p):return self.a[p[0]][p[1]]
    def tolist(self):return self.a
    def transpose(self):return Mat(zip(*self.a))
    def rref(self):
        R=[r[:]for r in self.a]
        j0=0
        for i in range(self.n):
            j=next((k for k in range(j0,self.m)if R[k][i]!=0),None)
            if j is None:continue
            R[j0],R[j]=R[j],R[j0]
            R[j0]=scale(R[j0],1/R[j0][i])
            for k in range(self.m):
                if k!=j0 and R[k][i]!=0:R[k]=diff(R[k],scale(R[j0],R[k][i]))
            j0+=1
            if j0==self.m:break
        return Mat(R),j0
    def rank(self):return self.rref()[1]
    def solve(self,ss):
        assert self.n==self.m==ss.m
        S,k=Mat([u+v for u,v in zip(self.a,ss.a,strict=True)]).rref()
        assert k==self.n and all(S[i,j]==(i==j)for i in range(k)for j in range(k))
        return Mat([u[k:]for u in S.a])
QM=Mat


gate=PP([2097168,-13180320,33516180,-44193600,31907700,-11979000,1830125])
num=PP([-8136,79296,-225880,278850,-157300,33275])
den=PP([40266,-159990,231825,-145200,33275])
l,r=Q(56512692,10**8),Q(56512693,10**8)
assert [(p.degree(), k) for p, k in gate.factor()[1]] == [(6, 1)]
assert gate(l)*gate(r)<0
for _ in range(145):
    m=(l+r)/2
    assert gate(m)!=0
    if gate(m)*gate(l)<0:r=m
    else:l=m
P.gate=gate;P.lower,P.upper=l,r;P.A=Algebra
Z,O=Algebra(0),Algebra(1)
eta=Algebra(PP([Q(0),Q(1)]))
e=Algebra(num)/(2*Algebra(den));f=(eta-e)/2;g=Algebra(Q(12,11))-e-f
root=lambda x:165*x**3-180*x**2+54*x-4
assert all(root(x)==0 for x in [e,f,g])
assert 0 < f.encl() < e.encl() < g.encl()
h=e/2;u=Algebra(Q(27,100));w=u/h
assert len([q for q in [e,f,g]if q!=u])==3
M,B,d6=low_tape(w)
A9=M
for x in (e,f,g):
    t=x/h
    v=[P.val(a,t)for a in B]
    A9=A9+[P.pad(v,len(A9))]
A9=[scale(v,h)for v in A9]
Cx=P.clocks(A9);co=[Z,e,f,g];J=[0,6,7,8]
assert [Cx[i]for i in J]==co and Cx[5]==u
F,U=P.engine(A9)
assert all(U(t)[i]==Cx[i]**n for n,S in enumerate(P.layers[:4],1)for t in S for i in J)
D6=[U(t)[5]-u**4 for t in sorted(P.layers[3])]
assert all(v==D6[0] and v!=0 for v in D6)
assert any(A9[i][5]!=0 for i in (7,8))
assert A9[6]==[(2*x+y)/3 for x,y in zip(P.pad(A9[3],6),P.pad(A9[4],6),strict=True)]
r4,r5,p6=[P.lift(9,J,P.rule(co,k))for k in (4,5,6)]
p5=r5
assert P.check(A9,p5,5,5)==P.unscaled(A9,p5,5,5)==17
assert P.check(A9,p6,6,5)==P.unscaled(A9,p6,6,5)==17
la=p5[-1]/p6[-1]
assert la==6/(1-g)
d=diff(r4,scale(r5,la));p=diff(p5,scale(p6,la))
assert p[-1]==0 and d[-1]!=0
v=scale(diff(p,P.adj(A9,d))[:-1],1/d[-1])
assert all(P.dot(v,F(t)[:8])==0 for S in P.layers[:4]for t in S)
A9=A9[:-1]+[lin(A9[-1],v)]
r5n=r5+[r5[-1]/2];r5n[-2]=r5n[-1]
r4n=r4+[la*r5n[-1]];r4n[-2]-=r4n[-1]
A10=add(A9,r5n,p6)
assert P.adj(A10,r4n)==p5+[Z] and P.adj(A10,r5n)==p6+[Z]
assert P.clocks(A10)[-1]==g
assert P.check(A10,r4n,4,6)==P.unscaled(A10,r4n,4,6)==37
assert P.check(A10,r5n,5,6)==P.unscaled(A10,r5n,5,6)==37
print('genuine contact at e, stage 6 nonzero D4 but zero output and real later causal taps')
print('real exact β4 and β5 through6 on width10, original pairs replayed')
