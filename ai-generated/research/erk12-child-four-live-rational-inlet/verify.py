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
sp.loader.exec_module(P);P.A=Q
Z=Q(0);O=Q(1)
def lin(a,b):return [u+v for u,v in zip(a,b,strict=True)]
def scale(a,x):return [x*u for u in a]
def diff(a,b):return [u-v for u,v in zip(a,b,strict=True)]
def idx(M,n):return M[:n]
def col_as_arr(M):return [M[i,0]for i in range(M.nrows())]
def fun(q,m):return P.fun(q,m)
def add(M,q,p):
    return M+[scale(diff(p,P.adj(M,q[:-1])),1/q[-1])]
def deriv(a,x):return P.val([k*v for k,v in enumerate(a) if k],x)
def trow(n,w,r,H):
    d=P.LL(w)*P.KK(r,w)-P.LL(r)*P.KK(w,w)
    b0= -H; b1=Q(0)
    T0=(P.KK(r,w)*b0-P.LL(r)*b1)/d
    T1=(P.LL(w)*b1-P.KK(w,w)*b0)/d
    kw=P.pad([deriv(v,w)for v in P.tape(w)],n);kw[6]-=1
    kr=P.pad([deriv(v,r)for v in P.tape(w)],n);kr[7]-=1
    return [-T0*v-T1*u for v,u in zip(kw,kr,strict=True)]
def fit_row(M,x,w,r,H):
    d=P.LL(w)*P.KK(r,w)-P.LL(r)*P.KK(w,w)
    b0=P.L(x)-H; b1=P.K(x,w)
    T0=(P.KK(r,w)*b0-P.LL(r)*b1)/d
    T1=(P.LL(w)*b1-P.KK(w,w)*b0)/d
    return P.grow(M,x,w,[(6,w,T0),(7,r,T1)])
def pooled(n,ii,a,W):
    q=P.lift(n,ii,a[:-1])
    for j,t in zip((3,4,10,11),W):q[j]=a[-1]*t
    return q
def step(M,r,s,k,x):
    q=[((1-x)*u-(k+1)*v)/(c-x)for c,u,v in zip(P.clocks(M),r,s,strict=True)]
    return q+[P.beta(0,k)-sum(q,Z)]
def grow_layers(k):
    while len(P.layers)<k:P.layers.append({v for u in P.layers[-1]for v in P.graft(u)})
E=(Q(2,3),Q(1,3)); W=(Q(5,9),Q(5,9),Q(-1,9)); TH=(Z,Z,Z,-O,Q(3),Z,Z,Z,Z,Z,Q(-3),O)
def construct(h,w,r,a,eta=Q(1,10),x=Q(37,100),y=Q(83,100)):
    e=2*h;z=h*w
    U=P.nodes([Z,z,r,a,e])
    b=fun([Z]+U,4)/fun(U,4)
    c=[Z,z,r,a,b,e]
    w4,w5,w6=(P.rule(c,m)for m in (4,5,6))
    assert len(set(c))==6 and all(s not in c for s in (x,y))
    R=P.nodes(c);assert fun(R,4)==0
    A7=P.grow(P.old6(w),w,w,[])
    r0=r/h
    A8=P.grow(A7,r0,w,[(6,w,P.K(r0,w)/P.KK(w,w))])
    Hv0=[Z,P.L(w),P.L(r0)-Q(5,16)*P.K(r0,w),Z,Z,Q(1,3)]
    mat=QM([[v[3],v[4]]for v in (w4,w5)])
    H=col_as_arr(mat.solve(QM([[-P.dot(v,Hv0)]for v in (w4,w5)])))
    A9=fit_row(A8,a/h,w,r0,H[0]);A10raw=fit_row(A9,b/h,w,r0,H[1])
    A10=[scale(v,h)for v in A10raw]
    Ii=[0,6,7,8,9]
    q4E,q5E=[pooled(10,Ii,v,E)for v in (w4,w5)]
    for q,m in ((q4E,4),(q5E,5)):
        assert P.check(A10,q,m,6)==P.unscaled(A10,q,m,6)==37
    q4W=pooled(11,Ii,w4,W)
    A11=add(A10,q4W,q5E)
    assert sum(A11[-1],Z)==e
    assert P.check(A11,q4W,4,7)==P.unscaled(A11,q4W,4,7)==85
    a12=[-2*v+3*u+t for v,u,t in zip(P.pad(A11[3],11),P.pad(A11[4],11),scale(trow(11,w,r0,eta),h),strict=True)]
    A12=A11+[a12]
    assert sum(a12,Z)==e
    FF,UV=P.engine(A12)
    ep=lambda t:2*FF(t)[3]+FF(t)[4]-3*e**(P.size(t)-1)
    f=((),)*4
    assert ep((f,))!=0 and P.dot(TH,FF((f,)))==eta*ep((f,))
    assert all(P.dot(TH,FF(t))==0 for C in P.layers[:5]for t in C)
    assert all(P.dot(TH,FF(t))==eta*ep(t)for t in P.layers[5])
    r6w=pooled(12,Ii,w6,W)
    coeff=(P.dot(r6w,FF((f,)))-P.beta(5,6))/(eta*ep((f,)))
    assert coeff!=0
    r6=diff(r6w,scale(TH,coeff))
    assert P.check(A12,r6,6,6)==P.unscaled(A12,r6,6,6)==37
    q5=step(A12,pooled(12,Ii,w5,W),r6,5,x)
    A13=add(A12,q5,r6)
    assert sum(A13[-1],Z)==x
    assert P.check(A13,q5,5,7)==P.unscaled(A13,q5,5,7)==85
    q4=step(A13,P.pad(q4W,13),q5,4,y)
    A14=add(A13,q4,q5)
    assert sum(A14[-1],Z)==y
    grow_layers(8)
    assert P.check(A14,q4,4,8)==P.unscaled(A14,q4,4,8)==200
    print('active clocks through initial bank',*[str(v)for v in c],'H correction not Jacobi',str(coeff))
    print('raw group width14 4th Beta true through8, masses',*[round(float(v),9)for v in [q4W[-1],q5[-1],q4[-1]]])
    return A10,A11,A12,A13,A14,q4W,r6,q5,q4,b,coeff
def rank_check(M,k,m):
    grow_layers(k)
    F,_=P.engine(M)
    f=[F(t)for S in P.layers[:k]for t in sorted(S)]
    out=[z+[P.beta(j,m)]for j,S in enumerate(P.layers[:k])for t,z in ((t,F(t))for t in sorted(S))]
    return QM(f).rank(),QM(out).rank()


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
    dn=diff(r4,scale(q5,lam))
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


# Untuned fixture: full rooted replay and the hypothesis of the pure-support low veto.
A10b,b5,_,b6,J,v,_=f4(5,Q(1,5),Q(3,2),[Q(41,100),Q(53,100),Q(74,100),Q(87,100)])
b4=[5*q/(1-x)for q,x in zip(b5,v,strict=True)];b4+=[P.beta(0,4)-sum(b4,Z)]
A11b=add(A10b,b4,b5)
assert P.check(A11b,b4,4,7)==P.unscaled(A11b,b4,4,7)==85
R5b=P.nodes([v[i]for i in J[:-1]]);R6b=P.nodes([v[i]for i in J])
assert fun(R5b,5)!=0 and fun(R6b,4)!=0
js=J+[10];cs0=P.clocks(A11b)
UV=P.engine(A11b)[1](((((),),),))
dev=[UV[j]-cs0[j]**4 for j in js]
W=QM([[cs0[j]**k for k in range(7)]for j in js])
Dcoef=col_as_arr(W.solve(QM([[d]for d in dev])))
s6=sum((v[i]for i in J),Z)
assert Dcoef[5]+s6*Dcoef[6]==0
print('untuned exact fixture has the comparative pure-support fourth-child mark obstruction')
