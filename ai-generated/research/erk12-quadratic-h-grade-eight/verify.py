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
sp.loader.exec_module(P)

from flint import fmpq as FR
K=P.A
P.gate=PP([34264,-481888,547239])
P.lower=FR(7801548024,10**11);P.upper=FR(7801548025,10**11)
assert P.gate(P.lower)*P.gate(P.upper)<0
Q=lambda a,b=1: K(FR(a,b))
K.__str__=lambda self: str(self.p)
K.__float__=lambda self: float(self.encl().mid())
K.__abs__=lambda self: abs(self.encl())
class QM:
    def __init__(self,M):
        self.M=[[K(x)for x in row]for row in M]
    def __getitem__(self,z):
        i,j=z;return self.M[i][j]
    def nrows(self):return len(self.M)
    def ncols(self):return len(self.M[0])
    def transpose(self):return QM(zip(*self.M))
    def rref(self):
        z=[row[:]for row in self.M];row=0
        for j in range(self.ncols()):
            v=next((i for i in range(row,len(z)) if z[i][j]!=0),None)
            if v is None:continue
            z[row],z[v]=z[v],z[row]
            q=z[row][j];z[row]=[x/q for x in z[row]]
            for i in range(len(z)):
                if i==row or z[i][j]==0:continue
                u=z[i][j];z[i]=[x-u*y for x,y in zip(z[i],z[row],strict=True)]
            row+=1
            if row==len(z):break
        return QM(z),row
    def rank(self):return self.rref()[1]
    def det(self):
        if self.nrows()!=self.ncols():raise ValueError()
        mat=[r[:]for r in self.M];d=Q(1)
        for j in range(len(mat)):
            p=next((i for i in range(j,len(mat))if mat[i][j]!=0),None)
            if p is None:return Q(0)
            if p!=j:d=-d;mat[j],mat[p]=mat[p],mat[j]
            v=mat[j][j];d=d*v
            for i in range(j+1,len(mat)):
                u=mat[i][j]/v
                if u==0:continue
                mat[i]=[r-u*s for r,s in zip(mat[i],mat[j],strict=True)]
        return d
    def solve(self,u):
        n=self.ncols()
        v,r=QM([a+b for a,b in zip(self.M,u.M,strict=True)]).rref()
        if r<n or any(v[i,i]!=1 for i in range(n)):raise ZeroDivisionError()
        return QM([a[n:]for a in v.M[:n]])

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
def Gbase(S,H):
    out=[Z]*4
    for j,x in enumerate(S):
        p=P.nodes(S[:j]+S[j+1:]);out=lin(out,scale(p,H[j]/P.val(p,x)))
    return out


T0=[Q(i)for i in range(4)]
TH3=[-O,Q(3),Q(-3),O]
TH2=[O,Q(-2),O,Z]
Wc=[P.val(P.nodes(T0[:i]+T0[i+1:]),Q(1,3))/
    P.val(P.nodes(T0[:i]+T0[i+1:]),v)for i,v in enumerate(T0)]
def model(h,w,r,a,b):
    e=2*h; z=w*h; r0=r/h
    S=[Z,z,r]; H=[Z,P.L(w),P.L(r0)-Q(5,16)*P.K(r0,w)]
    B=[Z]*3
    for i,x in enumerate(S):
        pp=P.nodes(S[:i]+S[i+1:])
        B=lin(B,scale(pp,H[i]/P.val(pp,x)))
    R3=P.nodes(S);R6=P.nodes(S+[a,b,e])
    A3,A4,A5=[fun(R6,m)for m in (3,4,5)]
    def pay(G):
        a,b,c,d=[fun(G,j)for j in (3,4,5,6)]
        return [A5*a-A3*c,A5*b-A4*c,6*A4*d-5*A5*c]
    basis=[Xp(R3,k0)for k0 in (0,1,2)]
    mat=QM([pay(g)for g in basis]).transpose()
    u=col_as_arr(mat.solve(QM([[-v]for v in pay(B)])))
    G=padd(B,P.mul(R3,u))
    assert all(v==0 for v in pay(G))
    g5=fun(G,5);g6=fun(G,6)
    x=1-6*g6/g5
    G2=padd(G,scale(R6,-g5/A5))
    assert all(fun(G2,m)==0 for m in (3,4,5))
    return e,z,x,G,G2
def vembed(W,n=12):
    return P.lift(n,[3,4,8,11],W)
def calc(h,w,r,a,b,y,t5,t4,verbose=True):
    e,z,x,G,G2=model(h,w,r,a,b)
    c=[Z,z,r,a,b,e]
    assert all(u!=v for j,u in enumerate(c+[x])for v in (c+[x])[:j]) and all(v!=1 for v in c+[x,y])
    ep=-9*(P.val(G,e)-Q(1,3));assert ep!=0
    A7=P.grow(P.old6(w),w,w,[]);r0=r/h
    A8=P.grow(A7,r0,w,[(6,w,P.K(r0,w)/P.KK(w,w))])
    def rawj(j,ni):
        return [(1-j)*u+j*v+t for u,v,t in zip(P.pad(A8[3],ni),P.pad(A8[4],ni),trow(ni,w,r0,ep*Q(j*(j-1),2)),strict=True)]
    A9=A8+[rawj(2,8)]
    A10=fit_row(A9,a/h,w,r0,P.val(G,a))
    A11=fit_row(A10,b/h,w,r0,P.val(G,b))
    A12=[scale(t,h)for t in A11+[rawj(3,11)]]
    raw=(3,4,8,11)
    honest=[0,6,7,9,10]
    def out(n,b):
        q=P.lift(n,honest,b[:5])
        for i,t in zip(raw,Wc,strict=True):q[i]=b[5]*t
        for i in range(6,len(b)):q[12+i-6]=b[i]
        return q
    r6=diff(out(12,P.rule(c,6)),scale(vembed(TH2),fun(G,6)/ep))
    assert P.check(A12,r6,6,6)==P.unscaled(A12,r6,6,6)==37
    q5=lin(out(13,P.rule(c+[x],5)),scale(vembed(TH3,13),t5));A13=add(A12,q5,r6)
    assert sum(A13[-1],Z)==x
    assert P.check(A13,q5,5,7)==85
    p4=lin(out(13,P.rule(c+[x],4)),scale(vembed(TH3,13),t4))
    q4=P.pad(p4,14);q4[12]=p4[12]/2;q4[-1]=q4[12];A14=add(A13,q4,P.pad(q5,13))
    assert sum(A14[-1],Z)==x
    grow_layers(8);F,U=P.engine(A14)
    cs=P.clocks(A14)
    f=((),)*4;vu=U(f);ee=2*vu[3]+vu[4]-3*e**5
    H=[(d-u**5)/ee for d,u in zip(vu,cs,strict=True)]
    assert all(H[i]==P.val(G2,cs[i])for i in honest+[12,13])
    assert sum(Wc[j]*H[i]for j,i in enumerate(raw))==P.val(G2,e)

    # The fourth-Beta repeat leaves all scalar and relevant low profiles fixed.
    r3=P.pad(out(13,P.rule(c+[x],3)),14)
    assert all(P.dot(r3,F(t))==P.beta(n-1,3) for n,S in enumerate(P.layers[:7],1)for t in S if n<7 or len(t)>1)
    th3=vembed(TH3,14)
    rows6=[t for S in P.layers[:6]for t in sorted(S)]
    rows5=[t for S in P.layers[:5]for t in sorted(S)]
    def defects(M,q,m,k):
        return [P.beta(P.size(t)-1,m)-P.dot(P.adj(M,q),F(t)[:len(M)]) for t in rows6]
    d4=defects(A13,p4,5,6)
    def g3(q):
        return [q[j]-q[12]*q5[j]/q5[12]-q[13]*(q4[j]-q4[12]*q5[j]/q5[12])/q4[13] for j in range(12)]
    d3=defects(A14,r3,4,6);r31=lin(r3,th3);d31=defects(A14,r31,4,6)
    Ra=[p4[j]-p4[12]*q5[j]/q5[12]for j in range(12)]
    B0=g3(r3);B1=g3(r31)
    m0=diff(scale(d4,B0[11]),scale(d3,Ra[11]))
    m1=diff(diff(scale(d4,B1[11]),scale(d31,Ra[11])),m0)
    head=[F(t)[:10]for t in rows6]
    mr=QM([p+[-u]for p,u in zip(head,m1,strict=True)])
    sol,_=linsols(mr,m0)
    if sol is None:
        if verbose:print('no one prospective last-rank match',mr.rank(),a,b)
        return None
    zeta=sol[-1]
    r3=lin(r3,scale(th3,zeta))
    Bq=g3(r3);d3=defects(A14,r3,4,6)
    gl=[]
    for j in range(8,12):
        _,K1=linsols(QM([F(t)[:j]for t in rows5]),[Z]*len(rows5))
        for v in K1:
            t=[P.dot(v,F(t)[:j])for t in rows6]
            if any(t):gl.append((j,v,t))
    mat=QM([scale(v,Ra[j])+scale(v,Bq[j]) for j,k,v in gl]).transpose()
    coeff,_=linsols(mat,d4+d3)
    if coeff is None:
        if verbose:print('no high match after last-rank payment',mat.rank(),a,b,zeta)
        return None
    T=A14[:12]
    for k,(j,v,unused) in zip(coeff,gl,strict=True):T[j]=lin(T[j],scale(v,k))
    M13=add(T,q5,r6);M14=add(M13,q4,q5)
    assert P.check(M13,p4,4,7)==P.unscaled(M13,p4,4,7)==85
    assert P.check(M13,q5,5,7)==P.unscaled(M13,q5,5,7)==85
    assert P.check(M14,q4,4,8)==P.unscaled(M14,q4,4,8)==200
    assert P.check(M14,r3,3,7)==P.unscaled(M14,r3,3,7)==85
    print('QUADRATIC H success',*[float(t)for t in (h,w,r,a,b,x,x,zeta)],'rank',mat.rank())
    return M14,r3,q4,P.pad(q5,14),raw,Wc,G,G2



def exit_mass(A14,r3,q4,q5,raw,Wc):
    def mass(q):
        m=sum((q[i]for i in raw),Z)
        return m,q[raw[-1]]-m*Wc[-1]
    u,v,w=map(mass,(r3,q4,q5))
    L=QM([[u[i],-4*v[i]]for i in range(2)])
    if L.det()==0:return None
    p,s=col_as_arr(L.solve(QM([[-20*t]for t in w])))
    return p,s,s*s-4*p


t=Q(1,1000)
u=calc(Q(1,5),Q(3,2),Q(1,4),Q(3,5),K(PP([0,1])),Q(83,100),t,Q(25,3)*t)
A14,r3,q4,q5,raw,Wc,G,G2=u
F,U=P.engine(A14);size5=((),)*4;tall=(((),),)
c=P.clocks(A14);e=c[3]
eps=2*U(size5)[3]+U(size5)[4]-3*e**5
H=[(U(size5)[i]-e**5)/eps for i in raw]
Ds=[U(tall)[i]-e**3 for i in raw]
assert [d/((Q(1,5))**3)for d in Ds]==[Q(4),Q(-8),Q(-20),Q(-32)]
assert P.dot(TH3,H)==0
assert P.dot(Wc,[u*v for u,v in zip(H,Ds,strict=True)])==0
assert P.dot(Wc,H)==P.val(G2,e)
ep=H[2]-2*H[1]+H[0]
assert ep!=0
print('cubic interpolation kills the actual D H mixed term; size-five second difference is nonzero')
p,s,disc=exit_mass(*u[:6])
assert p==0 and s==1-e
print('this fixed phase only cancels both raw output directions at the two clocks e,1')
