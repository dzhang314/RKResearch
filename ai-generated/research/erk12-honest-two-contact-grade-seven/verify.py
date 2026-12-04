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
P.gate=PP([176,-1523,-9060,15279])
P.lower=FR(8148809034241479544,10**20);P.upper=FR(8148809034241479545,10**20)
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




def fit(M,x,w,r,H):
    d=P.LL(w)*P.KK(r,w)-P.LL(r)*P.KK(w,w)
    b0=P.L(x)-H;b1=P.K(x,w)
    T0=(P.KK(r,w)*b0-P.LL(r)*b1)/d
    T1=(P.LL(w)*b1-P.KK(w,w)*b0)/d
    return P.grow(M,x,w,[(6,w,T0),(7,r,T1)])
def slopes(base,da,du,g5,gH1):
    # Pay two marks by the two true same-clock physical contrasts.
    mm=QM([[da,du],[base[0]*da,base[1]*du]])
    return col_as_arr(mm.solve(QM([[-g5],[-gH1]])))
def dual(ha,hu,ta,tu,hx,y,l5=Z,l6=Z):
    h,w,r,a=Q(1,2),Q(2,3),Q(1,4),K(PP([0,1]));u=O;z=w*h
    cs=[Z,z,r,a,u]
    N=P.nodes(cs)
    p3,p4,p5,p6=[fun(N,j)for j in (3,4,5,6)]
    assert p3*p5*p6+p4*p5*p5-2*p4*p4*p6==0
    x=1+p5*p6/(p4*p6-p5*p5)
    assert all(t not in cs for t in (x,y)) and y!=x
    Nx=P.nodes(cs+[x])
    assert fun(Nx,4)*p6==fun(Nx,5)*p5
    assert fun(Nx,3)*p6==fun(Nx,5)*p4
    r0=r/h
    A7=P.grow(P.old6(w),w,w,[])
    A8=P.grow(A7,r0,w,[(6,w,P.K(r0,w)/P.KK(w,w))])
    A9=fit(A8,a/h,w,r0,ha)
    A10=fit(A9,u/h,w,r0,hu)
    A11=fit(A10,a/h,w,r0,ta);A12=fit(A11,u/h,w,r0,tu)
    M13=[scale(r,h)for r in fit(A12,x/h,w,r0,hx)]
    I=[0,6,7,8,9,12]
    d_a=ta-ha;d_u=tu-hu
    assert d_a!=0 and d_u!=0
    ws=[Z,Z,Z,Z,Z,Z,P.L(w),P.L(r0)-Q(5,16)*P.K(r0,w),ha,hu,ta,tu,hx]
    def row(m,la):
        q=P.lift(13,I,P.rule(cs+[x],m))
        lu=(-P.dot(q,ws)-la*d_a)/d_u
        q[8]-=la;q[10]=la;q[9]-=lu;q[11]=lu
        return q
    r5,r6=row(5,l5),row(6,l6)
    for q,j in ((r5,5),(r6,6)):
        assert P.check(M13,q,j,6)==P.unscaled(M13,q,j,6)==37
    q5=step(M13,r5,r6,5,y);M14=add(M13,q5,r6)
    assert P.check(M14,q5,5,7)==P.unscaled(M14,q5,5,7)==85
    c=P.clocks(M14);I=I+[13]
    f=((),)*4;F,U=P.engine(M14);V=U(f)
    ep=2*V[3]+V[4]-3
    H=[(v-c0**5)/ep for v,c0 in zip(V,c,strict=True)]
    def mk(m):
        q=P.lift(14,I,P.rule(cs+[x,y],m))
        l1,l2=slopes([a,u],d_a,d_u,P.dot(q,H),P.dot(q,[h0*c0 for h0,c0 in zip(H,c,strict=True)]))
        q[8]-=l1;q[10]=l1;q[9]-=l2;q[11]=l2
        return q
    p4,r3=mk(4),mk(3)
    B6=[t for S in P.layers[:6]for t in sorted(S)]
    B5=[t for S in P.layers[:5]for t in sorted(S)]
    def defect(q,m):
        return [P.beta(P.size(t)-1,m)-P.dot(P.adj(M14,q),F(t)) for t in B6]
    q4coeff=[p4[j]-p4[13]*q5[j]/q5[13] for j in (11,12)]
    q3coeff=[r3[j]-r3[13]*q5[j]/q5[13] for j in (11,12)]
    RR=QM([q4coeff,q3coeff])
    if RR.det()==0:
        print('singular true twin high det after scalar gate');return
    block=RR.solve(QM([defect(p4,5),defect(r3,4)]))
    D1,D2=[block.M[j]for j in (0,1)]
    A0=QM([F(t)[:11]for t in B6]);A1=QM([F(t)[:12]for t in B6])
    row1,ns=linsols(A0,D1);row2,ms=linsols(A1,D2)
    if row1 is None or row2 is None:
        print('high mismatch',A0.rank(),A1.rank(),row1 is not None,row2 is not None)
        return
    assert all(P.dot(row1,F(t)[:11])==P.dot(row2,F(t)[:12])==0 for t in B5)
    A13=M13[:11]+[lin(M13[11],row1),lin(M13[12],row2)]
    A14=add(A13,q5,r6)
    for q,m in ((q5,5),(p4,4),(r3,3)):
        assert P.check(A14,q,m,7)==P.unscaled(A14,q,m,7)==85
    print('two honest twin β3 β4 β5 all true through7, x, y, two-row high determinant',
          *[float(v)for v in (x,y,RR.det())])
    return A14,r3,p4,q5,c,H,cs+[x,y],I
if __name__=='__main__':
    assert dual(Q(1,7),Q(1,3),Q(-2,7),Q(1,5),Q(-1,8),Q(83,100)) is not None
