"""Certify weighted rooted-tree identities on nine, ten, and eleven stages.

The exact coefficient field is a real specialization of a degree-12 rational
quotient. This is not an ordinary order-12 Runge–Kutta method.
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

# The real root encodes the physical seventh clock, with the old rough
# clock a rational function obtained from the linear subresultant.
gate=PP([-87385929786054256831,3077316023539530024228,-35576093012795626435530,
    -202763020575465420999536,9373603940073223141400868,-96432420357600105538082472,
    494803225085545525461981368,-1477637480923554816285798240,
    2721295521440278851205653120,-3123291279772062623578622400,
    2157802702434656441942184000,-803449680987088226923920000,116317936599803276797800000])
ep=PP([3999123691668,-515344885907760,13862407056712209,-133324186257912690,
    635449930571586888,-1646249190634246140,2296140849979206120,-1554203269245547800,
    366224145202278000])
eq=PP([2676949114084,139396989743164,-5462360417290842,54741919701495346,
    -244007472637059812,575153915585186460,-745768827544416720,499057204140415800,
    -132249711304458000])
ll,hh=Q(8490450,10**8),Q(8490452,10**8)
assert [(g.degree(),e)for g,e in gate.factor()[1]]==[(12,1)]
assert gate(ll)*gate(hh)<0
for _ in range(130):
    md=(ll+hh)/2
    assert gate(md)!=0
    if gate(md)*gate(ll)<0:hh=md
    else:ll=md
P.gate=gate;P.lower,P.upper=ll,hh
P.A=Algebra
Z,O=Algebra(0),Algebra(1)
r=Algebra(PP([Q(0),Q(1)]));e=-Algebra(eq)/Algebra(ep)
assert 165*e**3-180*e**2+54*e-4==0
assert e.encl()>Q(3433,10000) and e.encl()<Q(3434,10000)
z=Algebra(Q(11,50));h=e/2;w=z/h
P3=P.nodes([Z,z,r]);L=P.nodes([Z,z,r,e]);lam=fun(L,5)/fun(L,6)
a=1-(5*fun(P3,5)-6*lam*fun(P3,6))/(fun(P3,4)-lam*fun(P3,5))
Pa=P.nodes([Z,z,r,a])
assert fun(Pa,4)==lam*fun(Pa,5)
b=1-6*fun(Pa,6)/fun(Pa,5)
C=[Z,z,r,a,b]
assert 5/(1-b)==lam and fun(P.nodes(C),4)==fun(P.nodes(C),5)==0
assert all(x!=y for i,x in enumerate(C+[e,O])for y in (C+[e,O])[:i])
print('chronological genuine clocks',*[x.encl().str(12)for x in C], 'old raw e',e.encl().str(12))

Dmon=list(map(Algebra,[Q(0),Q(-4,165),Q(18,55),Q(-12,11),Q(1)]))
assert all(fun(Dmon,m)==0 for m in (4,5,6))
assert P.val(Dmon,e)==0
A6,B,d6=low_tape(w)
F6,U6=P.engine(A6)
assert all((2*F6(t)[3]+F6(t)[4])/3==2**(P.size(t)-1)for S in P.layers[:5]for t in S)
print('the physically distinct rough pair has the exact pooled scalar profiles through order five')
D=scale(Dmon,d6*h**4/P.val(Dmon,z))
A8=A6
for x in [r,a]:
    d=P.val(D,x)/h**4
    u=x/h
    row=[P.val(v,u)+d*v[4]for v in B]
    assert sum(row,Z)==u
    A8=A8+[P.pad(row,len(A8))]
A8=[scale(v,h)for v in A8]
I=[0,5,6,7];F,U=P.engine(A8);C8=P.clocks(A8)
assert all(U(t)[i]==C8[i]**n for n,S in enumerate(P.layers[:3],1)for t in S for i in I)
assert all(U(t)[i]==C8[i]**4+P.val(D,C8[i])for t in P.layers[3]for i in I)
def pool(m):
    ww=P.rule(C[:4]+[e],m)
    rr=P.lift(8,I,ww[:-1])
    rr[3]=2*ww[-1]/3;rr[4]=ww[-1]/3
    assert ww[-1]!=0
    return rr
p5,p6=pool(5),pool(6)
assert P.check(A8,p5,5,5)==P.unscaled(A8,p5,5,5)==17
assert P.check(A8,p6,6,5)==P.unscaled(A8,p6,6,5)==17
qq4,qq5=(P.lift(9,I+[8],P.rule(C,k))for k in (4,5))
E=diff(p5,scale(p6,lam));V=diff(qq4,scale(qq5,lam))
assert V[-1]==0 and E[-1]==0 and V[-2]!=0 and E[3]!=0
G=scale(diff(E,P.adj(A8,V[:-1]))[:-1],1/V[-2])
assert all(P.dot(G,F(t)[:7])==0 for S in P.layers[:4]for t in S)
A8=A8[:-1]+[lin(A8[-1],G)]
A9=add(A8,qq5,p6)
assert P.adj(A9,qq4)==p5+[Z] and P.adj(A9,qq5)==p6+[Z]
assert P.clocks(A9)[-1]==b
F9,U9=P.engine(A9)
assert all(U9(t)[i]==C[j]**4+P.val(D,C[j]) for t in P.layers[3]for j,i in enumerate(I+[8]))
assert P.check(A9,qq4,4,6)==P.unscaled(A9,qq4,4,6)==37
assert P.check(A9,qq5,5,6)==P.unscaled(A9,qq5,5,6)==37
print('exact physical width9: both beta4 and beta5 through6, all original checks twice')
# First repeat b: the same-clock split preserves the lower nonunary
# profiles, while buying the order-seven unary ones.
q4=qq4+[qq4[-1]/2];q4[-2]=q4[-1]
A10=add(A9,q4,qq5)
assert P.clocks(A10)[-1]==b and q4[-1]!=0
F10,U10=P.engine(A10)
assert all(U10(t)[-1]==U10(t)[-2]for S in P.layers[:5]for t in S)
assert P.check(A10,q4,4,7)==P.unscaled(A10,q4,4,7)==85
q3=[4*v/(1-x)for v,x in zip(q4,P.clocks(A10),strict=True)]
q3+=[P.beta(0,3)-sum(q3,Z)]
A11=add(A10,q3,q4)
assert P.clocks(A11)[-1]==1 and q3[-1]!=0
grow_layers(8)
assert P.check(A11,q3,3,8)==P.unscaled(A11,q3,3,8)==200
assert all(not v.encl().contains(0)for v in (qq4[-1],qq5[-1],q4[-1],q3[-1],E[3]))
print('exact physical width10 beta4 through7, width11 beta3 through8, both original replays',q3[-1].encl().str(12))
print('no ordinary order or stage-count claim')
