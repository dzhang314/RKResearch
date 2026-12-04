"""Exact causal obstruction for the fixed five-node heterogeneous honest unit twin."""
from pathlib import Path
from os import environ
from hashlib import sha256
import importlib.util
from flint import fmpq_poly as PP
base=Path(environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
src=base/'erk12-early-live-e-two-mode-inlet'/'verify.py'
assert sha256(src.read_bytes()).hexdigest()=='0abf16f1bf2431008329b7adb77d30af5e9d82f69b4dad4be9f336a4c4edfd42'
sp=importlib.util.spec_from_file_location('early_unit_tape',src)
P=importlib.util.module_from_spec(sp);sp.loader.exec_module(P)


from flint import fmpq as FR
K=P.A
P.gate=PP([FR(1,15),FR(-8,11),FR(1)])
P.lower=FR(107580239,10**9);P.upper=FR(107580241,10**9)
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
def col_as_arr(M):return [M[i,0] for i in range(M.nrows())]
h,w,r=Q(1,2),Q(2,3),K(PP([0,1]))
z=h*w;a=Q(8,11)-r;r0=r/h
cs=[Z,O,z,r,a];I=[0,6,7,8,9]
assert all(v!=u for i,v in enumerate(cs)for u in cs[:i])
nodal=P.nodes(cs)
b3,b4,b5,b6=[P.fun(nodal,m)for m in (3,4,5,6)]
assert b3!=0 and b4==b5==0 and b6==Q(1,705672000)
assert P.fun([Z]+nodal,3)==b3
def lift(n,b):return P.lift(n,I,b)
r4,r5=(lift(10,P.rule(cs,m))for m in (4,5))
assert r4[6]!=0 and r5[6]==0
def row(q,y,H):
    d=P.LL(w)*P.KK(r0,w)-P.LL(r0)*P.KK(w,w)
    m=P.L(y)-H;n=P.K(y,w)
    aa=(P.KK(r0,w)*m-P.LL(r0)*n)/d
    bb=(P.LL(w)*n-P.KK(w,w)*m)/d
    return P.grow(q,y,w,[(7,w,aa),(8,r0,bb)])
def sc(v,n):return [n*a for a in v]
def rx(p,q):return [a-b for a,b in zip(p,q,strict=True)]
def append(A,p,q):
    return A+[sc(rx(q,P.adj(A,p[:-1])),1/p[-1])]
def step(A,p,q,m,y):
    w=[((1-y)*a-(m+1)*b)/(c-y)for a,b,c in zip(p,q,P.clocks(A),strict=True)]
    return w+[P.beta(0,m)-sum(w,Z)]
def widen(m):
    while len(P.layers)<m:P.layers.append({t for u in P.layers[-1]for t in P.graft(u)})
A7=P.grow(P.old6(w),Q(2),w,[]);A8=P.grow(A7,w,w,[])
A9=P.grow(A8,r0,w,[(7,w,P.K(r0,w)/P.KK(w,w))])
Ha=-(r5[7]*P.L(w)+r5[8]*(P.L(r0)-Q(5,16)*P.K(r0,w)))/r5[9]
A10=[sc(aa,h)for aa in row(A9,a/h,Ha)]
assert P.check(A10,r5,5,6)==37
p4=r4+[r4[6]/2];p4[6]=p4[-1]
A11=append(A10,p4,r5)
assert P.clocks(A11)[-1]==1 and P.check(A11,p4,4,7)==P.unscaled(A11,p4,4,7)==85
cx,cy,cz=Q(37,100),Q(61,100),Q(83,100)
def extension(Hx):
    f=((),)*4
    U0=P.engine(A11)[1](f)
    ep=2*U0[3]+U0[4]-3
    H=[(v-q**5)/ep for v,q in zip(U0,P.clocks(A11),strict=True)]
    assert H[6]!=H[10]
    A12=A11+[sc(row([[]]*11,cx/h,Hx)[-1],h)]
    r6=P.lift(12,I+[11],P.rule(cs+[cx],6))
    dx=-P.dot(r6,H+[Hx])/(H[10]-H[6])
    r6[6]-=dx;r6[10]=dx
    assert P.check(A12,r6,6,6)==37
    q5=step(A12,P.pad(r5,12),r6,5,cy);A13=append(A12,q5,r6)
    q4=step(A13,P.pad(p4,13),q5,4,cz);A14=append(A13,q4,q5)
    widen(8)
    assert P.check(A13,q5,5,7)==P.unscaled(A13,q5,5,7)==85
    assert P.check(A14,q4,4,8)==P.unscaled(A14,q4,4,8)==200
    J=I+[11,12,13];c=P.clocks(A14);U=P.engine(A14)[1](f)
    H=[(u-x**5)/ep for u,x in zip(U,c,strict=True)]
    low=P.dot(P.rule([c[i]for i in J],3),[(c[i]-1)*H[i]for i in J])
    return low,A14,q5,q4,r6,ep
d0=extension(Z)[0];d1=extension(O)[0]
param=-d0/(d1-d0)
d,A14,q5,q4,r6,eps=extension(param)
assert d==0
F,U=P.engine(A14);c=P.clocks(A14)
chain=()
cc={}
for j in range(1,7):
    cc[j]=chain
    chain=(chain,)
D2=[u-x*x for u,x in zip(U(cc[2]),c,strict=True)]
D3=[u-x**3 for u,x in zip(U(cc[3]),c,strict=True)]
assert all((D2[i]!=0)==(i==1)for i in range(14))
R=(1,2,3,4,5)
assert all((D3[i]!=0)==(i in R)for i in range(14))
assert c[1]==c[5]==z and c[2]==h and c[3]==c[4]==1
assert all(u!=v for i,u in enumerate((z,h,O))for v in (z,h,O)[:i])
assert D3[3]!=D3[4]
bush=((),)*4
def defec(t):
    n=P.size(t)
    return [v-x**(n-1)for v,x in zip(F(t),c,strict=True)]
ds=[defec(cc[k])for k in (3,4,5)]
ds.append([4*u+96*v for u,v in zip(defec(cc[6]),defec((bush,)),strict=True)])
J=[1,2,3,5]
qr=QM([[d[i]for d in ds]for i in J])
assert qr.det()!=0
actual=[P.val(nodal,x)for x in c]
u=col_as_arr(qr.solve(QM([[-actual[i]]for i in J])))
actual=[v+sum((p*d[i]for p,d in zip(u,ds,strict=True)),Z)for i,v in enumerate(actual)]
assert all(t==0 for t in actual[:11])
assert actual[11:]==[P.val(nodal,x)for x in (cx,cy,cz)]
assert P.dot(r6,actual[:12])==b6 and P.dot(q5,actual[:13])==0
flow=[P.dot(row,actual[:i])for i,row in enumerate(A14)]
assert flow[:12]==[Z]*12
assert flow[12]==b6/q5[12]!=0
assert flow[13]==-q4[12]*flow[12]/q4[13]
print('fixed honest unit split: the degree-one fifth-child mark can be paid by an affine amplitude choice')
print('2 old rough rows at z, 2 rough rows at unit; original size-two primitive singles out physical2')
print('actual zero-prefix state, old healthy clocks, and exact causal adjoint pivots checked')
print('third-Beta old five moment nonzero:',b3,'and sixth-Beta old five moment:',b6)
print('nonunit x incompatible with simultaneous P5, X P5 moments after eliminating the late echo')
