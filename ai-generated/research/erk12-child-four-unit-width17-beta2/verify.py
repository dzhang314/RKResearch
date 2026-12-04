"""Certified real beta-2 identities through tree order ten on 17 explicit stages.

The proof of exactness is the algebraic tree reduction in README.md, together
with the interval contraction below. The two rooted recursions are evaluated
independently as interval cross-checks, not as zero tests by themselves.
"""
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
    assert len(set(c))==6 and 1 not in c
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
    print('nonunit repeated β4 through7 exact',c9,c10,eta,q4[-1]); return A11,q4,r4,q5,I,c,eta

A11,q4,r4,q5,I,c,eta=test(Q(41,100),Q(53,100))
q3=[4*q/(1-x)for q,x in zip(q4,P.clocks(A11),strict=True)]
q3+=[P.beta(0,3)-sum(q3,Z)]
A12=add(A11,q3,q4)
assert sum(A12[-1],Z)==1
grow_layers(8)
assert P.check(A12,q3,3,8)==P.unscaled(A12,q3,3,8)==200
N=P.nodes(c);p5=P.nodes(c[:-1])
assert fun(N,4)==0 and fun(p5,5)!=0
print('true β3 through8 on rational physical width12, terminal mass',q3[-1],float(q3[-1]))

II=[0,5,6,7,8,9,10,11]
F,U=P.engine(A12);T=[t for S in P.layers[:5]for t in sorted(S)]
def onhonest(m):
    E=QM([[F(t)[i]for i in II]for t in T])
    R,K=linsols(E,[P.beta(P.size(t)-1,m)for t in T]);assert R and len(K)==2
    rr,kk=P.lift(12,II,R),[P.lift(12,II,k) for k in K]
    assert all(all(P.dot(v,F(t))==0 for t in T) for v in kk)
    assert P.check(A12,rr,m,5)==37-20
    return rr,kk
p6,k6=onhonest(6);p7,k7=onhonest(7)
assert k7[1][5]!=0 and P.clocks(A12).count(P.clocks(A12)[5])==1

def withfreedom(a,K,hv0,hv1):return lin(a,lin(scale(K[0],hv0),scale(K[1],hv1)))
def next_adv(x,y,z,w,v6=Z,v7=Z,j6=Z,j7=Z):
    _r6=withfreedom(p6,k6,j6,v6);_r7=withfreedom(p7,k7,j7,v7)
    r6=step(A12,_r6,_r7,6,x);A13=add(A12,r6,_r7)
    assert P.clocks(A13)[-1]==x
    assert P.check(A13,r6,6,6)==P.unscaled(A13,r6,6,6)==37
    r5=step(A13,P.pad(q5,len(A13)),r6,5,y);A14=add(A13,r5,r6)
    assert P.clocks(A14)[-1]==y
    assert P.check(A14,r5,5,7)==P.unscaled(A14,r5,5,7)==85
    r4=step(A14,P.pad(q4,len(A14)),r5,4,z);A15=add(A14,r4,r5)
    assert P.clocks(A15)[-1]==z
    assert P.check(A15,r4,4,8)==P.unscaled(A15,r4,4,8)==200
    r3=step(A15,P.pad(q3,len(A15)),r4,3,w);A16=add(A15,r3,r4)
    assert P.clocks(A16)[-1]==w
    grow_layers(9)
    G,H=P.engine(A16);CS=P.clocks(A16)
    J=II+list(range(12,16))
    assert all(rr[i]==0 for rr in [P.pad(r,16) for r in (r6,r5,r4,r3)] for i in range(16) if i not in J)
    assert all(H(t)[i]==CS[i]**(n) for n,S in enumerate(P.layers[:3],1)for t in S for i in J)
    ds=[H(((),(),()))[i]-CS[i]**4 for i in range(16)]
    assert all(H(t)[i]-CS[i]**4==ds[i] for t in P.layers[3]for i in J)
    bad=[(t,P.dot(r3,G(t))-P.beta(P.size(t)-1,3)) for S in P.layers[:9]for t in S if P.dot(r3,G(t))!=P.beta(P.size(t)-1,3)]
    assert all(len(t)==2 and all(P.size(u)==4 for u in t)for t,v in bad)
    R=P.dot(r3,[d*d for d in ds])
    assert all(v==R for t,v in bad)
    assert (R==0)==(not bad)
    return R,(A13,A14,A15,A16),(r6,r5,r4,r3),ds

x,y,z,w=Q(61,100),Q(73,100),Q(84,100),Q(96,100)

D0=[U(((),(),()))[i]-c**4 for i,c in enumerate(P.clocks(A12))]
def measures(x,y,z,w,v6=Z,v7=Z):
    xs=P.clocks(A12)
    d=D0
    s=withfreedom(p7,k7,0,v7)
    ws=[];bs=[]
    for m,a,b in zip((6,5,4,3),(withfreedom(p6,k6,0,v6),q5,q4,q3),(x,y,z,w),strict=True):
        kk=P.pad(a,len(xs))
        v=[((1-b)*u-(m+1)*uu)/(cc-b)for cc,u,uu in zip(xs,kk,s,strict=True)]
        mu=P.beta(0,m)-sum(v,Z)
        if not mu:return None
        d=d+[-P.dot(d,v)/mu]
        s=v+[mu];xs=xs+[b]
        ws.append(s);bs.append(mu)
    return P.dot(s,[a*a for a in d]),bs


G0,U0=P.engine(A12)
H5=[t for t in sorted(P.layers[4])]
def hprofile(M,J):
    F,U=P.engine(M);C=P.clocks(M)
    return [[U(t)[i]-C[i]**5 for i in J]for t in H5]

HH=hprofile(A12,II)
V0=[[D0[i]for i in II],HH[0],HH[3]]
print('D H0 H3 rank',QM(V0).rank())
ST=QM(V0)
if ST.rank()!=3:
    V0=[[D0[i]for i in II],HH[0],HH[5]];ST=QM(V0)
assert ST.rank()==3 and QM(V0+HH).rank()==3
print('D H0 H5 rank',QM([[D0[i]for i in II],HH[0],HH[5]]).rank())

def align(cast):
    return tuple(cast(v)for v in P.clocks(A12)),[tuple(cast(v)for v in q)for q in (p6,q5,q4,q3,p7,k7[1])], [tuple(cast(v)for v in a)for a in V0], [cast(P.beta(0,m))for m in (6,5,4,3,2)]
def field_gate(x,y,z,nu6,nu7,K):
    C, rr, V0, S0=K
    a,b,dd,e,f,dK=rr
    w=1-7/(99*(1-x)*(1-y)*(1-z))
    cs=list(C)+(T:=[x,y,z,w])
    V=[list(v)for v in V0];ss=[p+(nu7/1000)*v for p,v in zip(f,dK,strict=True)]
    masses=[];ws=[];GG=[0,5,6,7,8,9,10,11]
    for j,clock in enumerate(T):
        vals=[p+(nu6/1000)*v for p,v in zip(a,dK,strict=True)] if j==0 else rr[j]
        ns=12+j
        v=[((1-clock)*(vals[i]if i<len(vals)else 0)-(7-j)*ss[i])/(cs[i]-clock) for i in range(ns)]
        mu=S0[j]-sum(v)
        V=[d+[-sum(v[i]*e for i,e in zip(GG,d,strict=True))/mu] for d in V]
        ss=v+[mu];ws.append(ss);masses.append(mu);GG=GG+[ns]
    qold=[3*ss[i]/(1-cs[i]) if i!=11 else 0 for i in GG]
    mt=S0[-1]-sum(qold)
    AW=[-sum(a*b for a,b in zip(qold,r,strict=True))for r in V]
    init=[r[II.index(11)]for r in V]
    Hs=sum(p*b*b for p,b in zip(qold,V[0],strict=True))
    t=-(Hs*mt+AW[0]**2)/(mt*init[0]**2-Hs-2*AW[0]*init[0])
    qu=mt-t
    cur=[h+[(a-t*b)/qu]for h,a,b in zip(V,AW,init,strict=True)]
    qold[II.index(11)]=t
    q=qold+[qu]
    R3=sum(ss[i]*d*d for i,d in zip(GG,V[0],strict=True))
    mix=[sum(p*d*h for p,d,h in zip(q,cur[0],cw,strict=True))for cw in cur[1:]]
    return [1000000*R3,1000000*mix[0],100000*mix[1]],(cs,V,cur,ws,q,ss[11],masses+[qu],t)

from flint import arb,arb_mat,ctx
from functools import cache
ctx.prec=540

# Exact base identity. The coefficient of H3 is a nonzero rational;
# it solves the supposedly third independent mixed constraint.
HCD=[Q(1236311637,1529548951),-Q(1617372621,3059097902),Q(4227330687,39768272726)]
C0=P.clocks(A12)
assert all(sum((a*b for a,b in zip(HCD,q,strict=True)),Z)==C0[j]*d
           for j,d,q in zip(II,V0[0],zip(*V0),strict=True))
assert HCD[-1]!=0
assert p6[-1]==0 and p7[-1]*11880+q3[-1]==0

class Jet:
    def __init__(self,a=0,j=None):
        if isinstance(a,Jet):
            self.a,self.j=a.a,a.j
        else:
            self.a=arb(a)
            self.j=(arb(0),arb(0)) if j is None else tuple(map(arb,j))
    def __add__(self,b):
        b=Jet(b)
        return Jet(self.a+b.a,[u+v for u,v in zip(self.j,b.j,strict=True)])
    __radd__=__add__
    def __neg__(self):
        return Jet(-self.a,[-u for u in self.j])
    def __sub__(self,b):
        return self+-Jet(b)
    def __rsub__(self,b):
        return Jet(b)+-self
    def __mul__(self,b):
        b=Jet(b)
        return Jet(self.a*b.a,[u*b.a+self.a*v for u,v in zip(self.j,b.j,strict=True)])
    __rmul__=__mul__
    def __truediv__(self,b):
        b=Jet(b)
        assert not b.a.contains(0)
        r=self.a/b.a
        return Jet(r,[(u-r*v)/b.a for u,v in zip(self.j,b.j,strict=True)])
    def __rtruediv__(self,b):
        return Jet(b)/self
    def __pow__(self,k):
        assert k==2
        return self*self

def rat(s):
    a,b=s.split('.')
    return Q(int(a+b),10**len(b))
# Rational dyadic-independent centers; no numerical solve in the verifier.
center=[rat('0.59075144029950259223313734038107409398903214702663778834059862150122676850481016'),
        rat('0.97659609668484567812812350937150765547404317601129156981279896123434740068278592')]
rad=Q(1,10**45)
box=[arb(c,rad) for c in center]
K=align(Jet)
def FF(i):
    rr,info=field_gate(Jet(Q(73,250)),Jet(Q(209,500)),Jet(i[0],(1,0)),Jet(i[1],(0,1)),Jet(),K)
    return rr,info
mid,_=FF(center)
field,more=FF(box)
J0=arb_mat([v.j for v in mid[:2]])
JX=arb_mat([v.j for v in field[:2]])
t=J0.inv()
B=arb_mat([[t[i,j].mid()for j in range(2)]for i in range(2)])
E=arb_mat([[1,0],[0,1]])-B*JX
W=B*arb_mat([[v.a]for v in mid[:2]])
assert all(sum((abs(E[i,j])for j in range(2)),arb(0))<arb(Q(1,4))for i in range(2))
assert all(abs(W[i,0])<arb(rad/4)for i in range(2))
assert not B.det().contains(0)
assert field[2].a.contains(0)
C,V,VB,weights,q,unit,masses,share=more
assert all(not m.a.contains(0)for m in masses+[share])
assert unit.a.contains(0)
assert not (C[-1]-1).a.contains(0)
print('two-dimensional interval contraction: defect norm <1/4, displacement <radius/4, radius 10^-45')
print('all five newest masses are nonzero',*[v.a.str(8)for v in masses])
assert all(not (C[i]-C[j]).a.contains(0)for i in range(12,16)for j in range(i))
assert abs(masses[0].a)>arb(Q(1,100000)) and abs(masses[-1].a)>arb(Q(1,100000))

# Reconstruct the real strict rows on the certified box and independently
# enclose both original recursions. The exact proof uses the two gate
# equations and the closure of the low defect profiles, not these enclosures.
p=p7
prefix=[[arb(w)for w in row]for row in A12]
p=[arb(w)for w in p]
P.A=arb
cs=[v.a for v in C]
B2=[arb(0)]*17
J=II+list(range(12,17))
for j,x in zip(J,q,strict=True):
    B2[j]=x.a if isinstance(x,Jet) else arb(x)
Aseq=[];rseq=[]
for wt in weights:
    r=[v.a for v in wt]
    prefix=add(prefix,r,p)
    assert (sum(prefix[-1],arb(0))-cs[len(prefix)-1]).contains(0)
    Aseq.append(prefix);rseq.append(r)
    p=r
A17=add(prefix,B2,p)
assert (sum(A17[-1],arb(0))-1).contains(0)
Aseq.append(A17);rseq.append(B2)
grow_layers(10)
def tree_check(M,r,m,k):
    f,_=P.engine(M)
    @cache
    def phi(t):
        sons=[phi(s)for s in t]
        return [prod((P.dot(row,v[:i])for v in sons),start=arb(1))for i,row in enumerate(M)]
    n=0;max_bound=0
    for j,S in enumerate(P.layers[:k],1):
        for t in sorted(S):
            target=P.beta(j-1,m)
            zz=P.dot(r,f(t))-target
            uu=P.dot(r,phi(t))-target*j/P.density(t)
            assert zz.contains(0) and uu.contains(0)
            assert abs(zz)<arb('1e-20') and abs(uu)<arb('1e-20')
            max_bound=max(max_bound,float(zz.abs_upper()),float(uu.abs_upper()))
            n+=1
    return n,max_bound
for M,r,k,m,n in zip(Aseq,rseq,(6,7,8,9,10),(6,5,4,3,2),(37,85,200,486,1205),strict=True):
    count,mx=tree_check(M,r,m,k);assert count==n
    print('width',len(M),'beta',m,'both rooted-tree interval replays:',count,'max residual enclosure',format(mx,'.2e'))
print('analytic tree identities + certified real solution; no ordinary ERK order asserted')
