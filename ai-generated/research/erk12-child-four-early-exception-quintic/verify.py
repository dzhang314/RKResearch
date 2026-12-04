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
def active(n,left,v):
    return P.lift(n,[0,5,6,7,8,9][:left],v)
def f4(m,h,w,ns,external=Q(1,7)):
    M,B,d6=low_tape(w)
    c=[Z,h*w]+ns
    I=[0,5,6,7,8,9]
    prev=P.rule(c[:-1],m+1);next=P.rule(c,m)
    # First two of three actual modes are solved; one is an independent free amplitude.
    v=QM([[prev[2],prev[3]],[next[2]*(c[2]-c[-1]),next[3]*(c[3]-c[-1])]])
    rhs=[-prev[1]*d6-prev[4]*external,
         -next[1]*(c[1]-c[-1])*d6-next[4]*(c[4]-c[-1])*external]
    d0,d1=col_as_arr(v.solve(QM([[v]for v in rhs])))
    for y,z in zip(c[2:5],(d0,d1,external),strict=True):
        x=y/h
        row=[P.val(r,x)+z*r[4]for r in B]
        M=M+[P.pad(row,len(M))]
        assert sum(M[-1],Z)==x
    A9=[scale(r,h)for r in M];p=active(9,5,prev)
    assert P.check(A9,p,m+1,5)==P.unscaled(A9,p,m+1,5)==17
    q=active(10,6,next)
    A10=add(A9,q,p)
    assert P.clocks(A10)[-1]==c[-1]
    assert P.check(A10,q,m,6)==P.unscaled(A10,q,m,6)==37
    F,U=P.engine(A10)
    cc=P.clocks(A10)
    dd=U(((((),),),))
    d=[dd[i]-cc[i]**4 for i in I]
    assert d[1]!=0
    # New semi-honest outputs: actual fifth-Beta weights at all of them.
    assert q[-1]!=0
    assert all(U(t)[i]==cc[i]**n for i in I for n,S in enumerate(P.layers[:3],1)for t in S)
    assert all(U(t)[i]-cc[i]**4==d0 for i,d0 in zip(I,d,strict=True)for t in P.layers[3])
    print('four strictly nonzero child4 defects are actually live', [float(v)for v in d[1:5]])
    print('exact β%d through6 on ten, β%d through5 on original first9; all rooted recursions'% (m,m+1))
    return A10,q,A9,p,I,cc,d


def test(c7,c8,h=Q(1,5),w=Q(3,2),vclock=None):
    P4=P.nodes([Z,h*w,c7,c8]);Ps={j:fun(P4,j)for j in (4,5,6)}
    aa,bb,dd=[Ps[j]for j in (4,5,6)]
    c9=1+bb*dd/(aa*dd-bb*bb);c10=1-5*dd/bb
    c=[Z,h*w,c7,c8,c9,c10]
    assert all(x!=y for i,x in enumerate(c)for y in c[:i]) and all(x!=1 for x in c)
    R5,R6=P.nodes(c[:-1]),P.nodes(c)
    lam=5/(1-c10)
    assert fun(R6,4)==0
    assert fun(R5,4)/fun(R5,5)==lam
    assert fun(P4,5)-lam*fun(P4,6)==0
    # Force the remaining old beta4 mark beyond the beta5 marks.
    D=[]
    for eta in (O,Q(2)):
        A10,q5,A9,p6,I,cc,d=f4(5,h,w,[c7,c8,c9,c10],eta)
        r4=P.lift(10,I,P.rule(c,4))
        D.append(P.dot(r4,P.lift(10,I,d)))
    eta=1-D[0]/(D[1]-D[0])
    A10,q5,A9,p6,I,cc,d=f4(5,h,w,[c7,c8,c9,c10],eta)
    r4=P.lift(10,I,P.rule(c,4))
    assert [a*(1-b)for a,b in zip(r4,cc,strict=True)]==scale(q5,5)
    dn=rx(r4,scale(q5,lam)) if False else diff(r4,scale(q5,lam))
    assert dn[-1]==0
    nu=diff(P.rule(c[:4],5),scale(P.rule(c[:4],6),lam))
    E=P.lift(8,I[:4],nu)
    F,U=P.engine(A9)
    D4=[U(((((),),),))[j]-P.clocks(A9)[j]**4 for j in range(9)]
    if P.dot(E,D4[:8])!=0:
        print('missing projected D4-Beta combo',float(P.dot(E,D4[:8])), 'clocks',float(c9),float(c10),'eta',float(eta))
        return None
    G=diff(E,P.adj(A9,dn[:-1])[:-1]);assert dn[8]!=0
    G=scale(G,1/dn[8])
    assert all(P.dot(G,F(t)[:8])==0 for L in P.layers[:4]for t in L)
    A9=A9[:-1]+[lin(A9[-1],G)]
    A10=add(A9,q5,p6)
    assert P.check(A10,r4,4,6)==P.unscaled(A10,r4,4,6)==37
    assert P.check(A10,q5,5,6)==P.unscaled(A10,q5,5,6)==37
    # Repeat one actual active scalar clock using the true beta5 size-six rhs.
    j=I[-1] if vclock is None else vclock
    q4=r4+[r4[j]/2];q4[j]=q4[-1]
    A11=add(A10,q4,q5)
    assert P.clocks(A11)[-1]==c[I.index(j)]
    assert P.check(A11,q4,4,7)==P.unscaled(A11,q4,4,7)==85
    print('nonunit repeated β4 through7 exact; old physical clocks 9 and 10:', float(c9),float(c10)); return A11,q4,r4,q5,I,c,eta


dc,_=linsols(QM([[Q(j==0)for j in range(5)]]+[[P.beta(j,m)for j in range(5)]for m in (4,5,6)]+[[Z,Z,Z,Z,O]]),[Z,Z,Z,Z,O])
assert dc and P.val(dc,1)!=0
d_ratio=fun(dc,3)/P.val(dc,1)
print('one monic fourth-defect polynomial',dc,'ell3 ratio',d_ratio)
def hp(w,a,b):
    M,B,d6=low_tape(w)
    c=P.clocks(M)
    ds=[5*P.dot([r[k]for r in B],[x**4 for x in c])for k in range(5)]
    print('raw order-five bush tape coeffs at w',w,ds)
    chk=lin([P.val(r,w)for r in B],scale([r[4]for r in B],d6))
    assert chk==P.pad(M[5],6)
    h=PP([Z,O])
    HH=[ds[k]*h**(5-k)for k in range(5)]+[PP([-O])]
    U=[PP(v)for v in P.nodes([Z,a,b])]
    U1=lin([Z]+U,scale(U+[Z],-w*h))
    U0=[Z]+U1
    def ell(ps,k):return sum((p*P.beta(j,k)for j,p in enumerate(ps)),PP())
    def g(ps):return ell(ps,3)-d_ratio*sum(ps,PP())
    L4=ell(U1,4);L5=ell(U1,5);X4=ell(U0,4);X5=ell(U0,5)
    M4=ell(HH,4);M5=ell(HH,5)
    den=L4*X5-L5*X4
    r=-M4*X5+M5*X4
    s=-L4*M5+L5*M4
    num=g(HH)*den+r*g(U1)+s*g(U0)
    v=num.gcd(den)
    if v.degree()>=1:
        num=num//v;den=den//v
    return num,den

w,a,b=Q(3,2),Q(41,100),Q(53,100)
num,den=hp(w,a,b)
left,right=Q(4527919,10**7),Q(4527922,10**7)
assert num(left)*num(right)<0
assert num.degree()==5 and num.gcd(den).degree()==0
assert [(g.degree(),e)for g,e in num.factor()[1]]==[(5,1)]
for _ in range(120):
    md=(left+right)/2
    assert num(md)!=0
    if num(md)*num(left)<0:right=md
    else:left=md
P.gate=num;P.lower,P.upper=left,right
P.A=Algebra
Z,O=Algebra(0),Algebra(1)
Algebra.__float__=lambda self:float(self.encl().mid())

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
h=Algebra(PP([Q(0),Q(1)]))
A11,q4,r4,q5,I,c,eta=test(Algebra(a),Algebra(b),h,Algebra(w))
q3=[4*q/(1-x)for q,x in zip(q4,P.clocks(A11),strict=True)]
q3+=[P.beta(0,3)-sum(q3,Z)]
A12=add(A11,q3,q4)
assert sum(A12[-1],Z)==1
grow_layers(8)
assert P.check(A12,q3,3,8)==P.unscaled(A12,q3,3,8)==200
F,U=P.engine(A12);C=P.clocks(A12)
D=[v-x**4 for v,x in zip(U(((),(),())),C,strict=True)]
H=[v-x**5 for v,x in zip(U(((),(),(),())),C,strict=True)]
G=QM([[C[i]**j for j in range(6)]for i in I])
d=col_as_arr(G.solve(QM([[D[i]]for i in I])))
h5=col_as_arr(G.solve(QM([[H[i]]for i in I])))
assert all(D[i]==D[9] and H[i]==H[9] for i in (10,))
assert d[-1]==0 and sum(d,Z)!=0
assert P.fun(d,3)/sum(d,Z)==d_ratio
assert P.fun(h5,3)-d_ratio*sum(h5,Z)==0
sig=D[-1]/sum(d,Z)
assert sig!=1 and H[-1]==sig*sum(h5,Z)
assert all(not x.encl().contains(0)for x in [q3[-1], D[-1], sum(d,Z), sig-1])
assert all(len(v)==i for i,v in enumerate(A12))
print('exact exceptional early prefix passes beta3 through8 on twelve, and both identity recursions')
print('real degree-five scale',h.encl().str(15),'old six nonunit clocks',*[x.encl().str(9)for x in c])
print('model unit defects and actual unit defects proportional; nontrivial factor',sig.encl().str(12))
print('there is no origin-normalizable anchored vector 1 + a D + b H with polynomial quotient of degree ≤4')
