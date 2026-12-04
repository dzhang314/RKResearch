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
h=e/2;u=Algebra(Q(27,100));w=u/h
assert len([q for q in [e,f,g]if q!=u])==3
M,B,d6=low_tape(w)
A9=M
for x in (f,e,g):
    t=x/h
    v=[P.val(a,t)for a in B]
    A9=A9+[P.pad(v,len(A9))]
A9=[scale(v,h)for v in A9]
F0,U0=P.engine(A9)
dF=[P.val([j*c for j,c in enumerate(row)if j],f/h)for row in B]
Nf=[-v for v in dF]+[O]
assert all(P.dot(Nf,F0(t)[:7])==0 for S0 in P.layers[:4]for t in S0)
assert any(P.dot(Nf,F0(t)[:7])!=0 for t in P.layers[4])
A9=A9[:7]+[lin(A9[7],scale(Nf,Algebra(Q(1,97))))]+A9[8:]
Cx=P.clocks(A9);co=[Z,e,f,g];J=[0,7,6,8]
assert [Cx[i]for i in J]==co and Cx[5]==u
F,U=P.engine(A9)
assert all(U(t)[i]==Cx[i]**n for n,S in enumerate(P.layers[:4],1)for t in S for i in J)
D6=[U(t)[5]-u**4 for t in sorted(P.layers[3])]
assert all(v==D6[0] and v!=0 for v in D6)
assert any(A9[i][5]!=0 for i in (7,8))
assert P.pad(A9[7],7)!=[(2*x+y)/3 for x,y in zip(P.pad(A9[3],7),P.pad(A9[4],7),strict=True)]
r4,r5,p6=[P.lift(9,J,P.rule(co,k))for k in (4,5,6)]
p5=r5[:]
m5=r5[7]/3
m4=5*m5/(1-f)
for rr,mu in ((r5,m5),(r4,m4)):
    rr[7]-=mu
    rr[3]=2*mu/3;rr[4]=mu/3
    assert mu!=0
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
print('honest-e row shifted along a genuine order-four null; old rough e part retained at low order, later zero')
print('real exact β4 and β5 through6 on width10, original pairs replayed')
# A real second contact at f, not a nominal repeat of g:
# the disagreement (I-C)r4-5r5 has support only on the first pair.
x=f;xj=6;CA=P.clocks(A10)
assert CA[xj]==x and CA.count(x)==1
DD=[(1-c)*u-5*v for c,u,v in zip(CA,r4n,r5n,strict=True)]
assert all(v==0 for i,v in enumerate(DD)if i not in (3,4,7,8,9))
assert DD[3]+DD[4]+DD[7]==0 and DD[3]!=0
assert DD[8]+DD[9]==0 and DD[8]!=0
q4=[u+v/(c-x)if i!=xj else u/2 for i,(c,u,v)in enumerate(zip(CA,r4n,DD,strict=True))]
q4+=[r4n[xj]/2]
assert q4[3]==q4[4]==0
assert q4[-1]!=0 and sum(q4,Z)==P.beta(0,4)
A11=add(A10,q4,r5n)
assert P.clocks(A11)[-1]==x
assert P.check(A11,q4,4,7)==P.unscaled(A11,q4,4,7)==85
F11,U11=P.engine(A11)
assert all(U11(t)[-1]==x**n for n,S0 in enumerate(P.layers[:4],1)for t in S0)
assert any(U11(t)[-1]!=U11(t)[xj]for t in P.layers[4])
dG=[U11(t)[9]-U11(t)[8]for t in sorted(P.layers[4])]
dF=[U11(t)[-1]-U11(t)[xj]for t in sorted(P.layers[4])]
print('actual independent size5 differences at repeated f and g:',QM([dF,dG]).rank())
assert QM([dF,dG]).rank()==2
ij=next((i,j)for i in range(len(dF))for j in range(i+1,len(dF))if dF[i]*dG[j]-dF[j]*dG[i]!=0)
i,j=ij
jump_det=dF[i]*dG[j]-dF[j]*dG[i]
assert not jump_det.encl().contains(0)
print('genuine size-five jump minor, sorted child indices',ij,'det',jump_det.encl().str(12))
q3=[4*v/(1-y)for v,y in zip(q4,P.clocks(A11),strict=True)]
q3+=[P.beta(0,3)-sum(q3,Z)]
assert q3[-1]!=0
A12=add(A11,q3,q4)
grow_layers(8)
assert P.clocks(A12)[-1]==1
assert P.check(A12,q3,3,8)==P.unscaled(A12,q3,3,8)==200
WE=[i for i,v in enumerate(q3)if v!=0]
FF,UU=P.engine(A12)
assert all(UU(t)[i]==P.clocks(A12)[i]**n for n,S0 in enumerate(P.layers[:4],1)for t in S0 for i in WE)
assert q3[3]==q3[4]==0
assert QM([[UU(t)[i]-P.clocks(A12)[i]**5 for i in [0,6,7,8,9,10,11]]for t in P.layers[4]]).rank()==3
print('full early fifth-child deviation rank three')
assert q3[5]==0 and any(q3[i]!=0 and A12[i][5]!=0 for i in range(6,12))
print('true second f contact gives beta4/7 width11, beta3/8 width12; all live output sites truly through child4')
print('unit mass',q3[-1].encl().str(12),'carrier index 6 is still silent for q3 but causally used')
print('no ordinary bound asserted')
# All relevant children of size <=4 are true, so the first double
# exceptional root has total size 11, one above beta2's target.
p6=P.pad(p6,12)
p7=P.lift(12,[0,7,6,8,11],P.rule([Z,e,f,g,O],7))
assert P.check(A12,p6,6,5)==P.unscaled(A12,p6,6,5)==17
assert P.check(A12,p7,7,5)==P.unscaled(A12,p7,7,5)==17
assert p6[-1]==0 and p7[-1]*11880+q3[-1]==0
xx,yy,zz=map(Algebra,[Q(21,50),Q(-7,100),Q(-13,100)])
ww=1-Q(7,99)/((1-xx)*(1-yy)*(1-zz))
newraw=-(e-xx)*(1-yy)*m5/42
p7[3]=2*newraw/3;p7[4]=newraw/3;p7[7]-=newraw
assert newraw!=0
assert P.check(A12,p7,7,5)==P.unscaled(A12,p7,7,5)==17
rr=[p6,r5n,q4,q3];s=p7;M=A12
AA=[];WW=[]
for k,m,x,r in zip(range(6,10),(6,5,4,3),(xx,yy,zz,ww),rr,strict=True):
    s0=step(M,P.pad(r,len(M)),s,m,x)
    assert s0[-1]!=0
    if m==6: assert s0[3]!=0 and s0[4]!=0 and s0[3]==2*s0[4]
    if m<=5: assert s0[3]==0 and s0[4]==0
    M=add(M,s0,s)
    s=s0;AA.append(M);WW.append(s0)
    grow_layers(k)
    assert P.check(M,s,m,k)==P.unscaled(M,s,m,k)==sum(len(L)for L in P.layers[:k])
assert len(M)==16 and s[11]==0
print('old rough e masses twice and once at beta6, exactly zero thereafter',WW[0][3].encl().str(10),WW[0][4].encl().str(10))
A16=M;s3=s
u=[3*v/(1-c)if i!=11 else Z for i,(v,c)in enumerate(zip(s,P.clocks(A16),strict=True))]
lm=P.beta(0,2)-sum(u,Z)
t=lm/2 if lm!=0 else Algebra(Q(1,10000))
u[11]=lm-t;u+=[t]
A17=add(A16,u,s)
grow_layers(10)
assert P.check(A17,u,2,10)==P.unscaled(A17,u,2,10)==1205
assert all(g[-1]!=0 for g in WW)
F,U=P.engine(A17);C=P.clocks(A17)
assert all(U(t)[j]==C[j]**n for n,S in enumerate(P.layers[:4],1)for t in S for j,v in enumerate(u)if v!=0)
print('contact continuation exact β3/9 width16 and β2/10 width17; original checks twice all active child4 true')
print('free unit split total',lm.encl().str(12),'and nonunit clocks',*[v.encl().str(10)for v in (xx,yy,zz,ww)])
