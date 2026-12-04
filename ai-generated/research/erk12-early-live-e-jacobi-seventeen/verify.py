from dataclasses import dataclass
from pathlib import Path
from os import environ
from hashlib import sha256
from functools import cache
from math import prod,factorial
import importlib.util
from flint import arb as A,arb_mat,fmpq as Q,ctx
ctx.prec=330
public=Path(environ.get('RK_RESEARCH_DIR','/tmp/rk-moving/ai-generated/research'))/'erk12-early-live-e-two-mode-inlet'/'verify.py'
assert sha256(public.read_bytes()).hexdigest()=='0abf16f1bf2431008329b7adb77d30af5e9d82f69b4dad4be9f336a4c4edfd42'
sp=importlib.util.spec_from_file_location('e_old_exact',public)
P=importlib.util.module_from_spec(sp)
sp.loader.exec_module(P)
P.A=A
ctx.prec=330
Z=A();O=A(1)
def nk(v):
    assert 0 not in v,v
    return v
def ck(v):
    assert 0 in v and v.rad() < A('1e-19'),v
    return v
def rr(x,y=1):return A(Q(x,y))

@dataclass(frozen=True)
class D:
    v:object
    g:tuple
    def __add__(self,x):
        x=con(x)
        return D(self.v+x.v,tuple(i+j for i,j in zip(self.g,x.g,strict=True)))
    __radd__=__add__
    def __neg__(self):
        return D(-self.v,tuple(-i for i in self.g))
    def __sub__(self,x):return self+-con(x)
    def __rsub__(self,x):return con(x)+-self
    def __mul__(self,x):
        x=con(x)
        return D(self.v*x.v,tuple(i*x.v+self.v*j for i,j in zip(self.g,x.g,strict=True)))
    __rmul__=__mul__
    def __truediv__(self,x):
        x=con(x);v=self.v/nk(x.v)
        return D(v,tuple((i-v*j)/x.v for i,j in zip(self.g,x.g,strict=True)))
    def __rtruediv__(self,x):return con(x)/self
    def __pow__(self,n):
        assert n>=0
        if n==0:return con(1)
        v=self.v**(n-1)
        return D(v*self.v,tuple(n*v*x for x in self.g))
def con(x):return x if isinstance(x,D) else D(A(x),(Z,)*4)
def G(X):return X*(495*X**4-825*X**3+450*X**2-90*X+5)
def fun(q,m):
    return sum((x*Q(factorial(k),factorial(k+m+1))for k,x in enumerate(q)),0)
def times(a,b):
    p=[0]*(len(a)+len(b)-1)
    for j,v in enumerate(a):
        for k,w in enumerate(b):
            p[j+k]=p[j+k]+v*w
    return p
def nodes(q):
    a=[1]
    for x in q:a=times(a,[-x,1])
    return a
def system(h,w,r,a):
    e=2*h;z=w*h
    c=[0,e,z,r,a]
    p=nodes(c)
    return [G(z)/3-G(e)*P.L(w),
            G(r)/3-G(e)*(P.L(r/h)-Q(5,16)*P.K(r/h,w)),
            10**7*fun(p,4),10**7*fun(p,5)]
centers=[Q(int(s),10**38)for s in ('21951046727839969600461372406662697240',
   '182470217259423532342751659763379565840','60553625096213841785891288471141574380',
   '11634270819939569579135103623631870437')]
rad=Q(1,10**32);radA=A(rad)
cen=[A(x)for x in centers]
box=[A(x,rad)for x in centers]
def grad(V):
    return system(*(D(v,tuple(A(int(i==j))for j in range(4)))for i,v in enumerate(V)))
d0=grad(cen);d=grad(box)
J0=arb_mat([x.g for x in d0]);J=arb_mat([x.g for x in d])
Q0=J0.inv()
QI=arb_mat([[Q0[i,j].mid()for j in range(4)]for i in range(4)])
_ = nk(QI.det())
r0=QI*arb_mat([[x.v]for x in d0])
I4=arb_mat([[int(i==j)for j in range(4)]for i in range(4)])
W=I4-QI*J
offset=max(abs(r0[i,0]).upper()for i in range(4))/radA
Lip=max(sum((abs(W[i,j]).upper()for j in range(4)),Z)for i in range(4))
assert offset<rr(1,1000) and Lip<rr(1,10**20)
print('root certificate offset/radius and contraction norm:',offset.str(4),Lip.str(4))
box0=box
box=[A(cen[j]-r0[j,0],Lip*radA)for j in range(4)]
assert all(u.contains(v)for u,v in zip(box0,box,strict=True))
h,w,r,a=box
e=2*h;z=w*h
_=[nk(j)for j in (G(e),w,w-1,w-2,h)]
scale=1/(3*G(e))
H=lambda x:scale*G(x)
old=[Z,e,z,r,a]
P5=nodes(old)
nk(fun(P5,3));nk(fun(P5,6))
for m in (3,4,5,6):assert fun(list(map(Q,(0,5,-90,450,-825,495))),m)==0

def clock(M):return [sum(r,Z)for r in M]
def urow(M,x,w,taps):
    p=P.tape(w)
    row=P.pad([P.val(j,x)for j in p],len(M))
    for i,t,c in taps:
        dp=P.pad([P.val([k*j for k,j in enumerate(v) if k],t)for v in p],len(M))
        dp[i]=dp[i]-O
        row=[v-c*j for v,j in zip(row,dp,strict=True)]
    ck(sum(row,Z)-x)
    return M+[row]
def rule(c,m):
    return [P.fun(p,m)/nk(P.val(p,x))for i,x in enumerate(c)
            for p in (P.nodes(c[:i]+c[i+1:]),)]
def add(M,q,p,x):
    row=[(m-u)/nk(q[-1])for m,u in zip(p,P.adj(M,q[:-1]),strict=True)]
    ck(sum(row,Z)-x)
    M=M+[row]
    assert all(ck(v-u) is not None for v,u in zip(P.adj(M,q),p+[Z],strict=True))
    return M
def step(M,q,p,m,x,skip=-1):
    v=[((1-x)*u-(m+1)*r0)/nk(c-x) if i!=skip else Z for i,(u,r0,c) in enumerate(zip(q,p,clock(M),strict=True))]
    if skip>=0:ck((1-x)*q[skip]-(m+1)*p[skip])
    return v+[P.beta(0,m)-sum(v,Z)]
def trees(k):
    while len(P.layers)<k:P.layers.append({t for u in P.layers[-1]for t in P.graft(u)})
    return P.layers[:k]
def check(M,q,m,k):
    f,U=P.engine(M)
    @cache
    def phi(t):
        sons=[phi(v)for v in t]
        return [prod((P.dot(row,u[:i])for u in sons),start=O)for i,row in enumerate(M)]
    n0=0;mx=Z;ml=Z
    for n,S in enumerate(trees(k),1):
        for t in S:
            a=ck(P.dot(q,f(t))-P.beta(n-1,m));mx=max(mx,a.rad())
            a=ck(P.dot(q,phi(t))-P.beta(n-1,m)*n/P.density(t));ml=max(ml,a.rad())
            n0+=1
    return n0,mx,ml

II=[0,6,7,8,9]
r4=P.lift(10,II,rule(old,4));r5=P.lift(10,II,rule(old,5))
A7=urow(P.old6(w),A(2),w,[])
A8=urow(A7,w,w,[])
r0=r/h; a0=a/h
A9=urow(A8,r0,w,[(7,w,P.K(r0,w)/nk(P.KK(w,w)))])
det=nk(P.LL(w)*P.KK(r0,w)-P.LL(r0)*P.KK(w,w))
d0=P.L(a0)-H(a); d1=P.K(a0,w)
u=(P.KK(r0,w)*d0-P.LL(r0)*d1)/det
v=(P.LL(w)*d1-P.KK(w,w)*d0)/det
A10=[[h*q for q in s]for s in urow(A9,a0,w,[(7,w,u),(8,r0,v)])]
for q,m in [(r4,4),(r5,5)]:assert check(A10,q,m,6)[0]==37
r3=P.lift(11,II+[10],rule(old+[O],3))
r6=P.lift(11,II+[10],rule(old+[O],6))
A11=add(A10,r3,r4,O)
assert check(A11,r3,3,7)[0]==85 and check(A11,r6,6,6)[0]==37
print('first old unit exact: true Beta3 through7 and Beta6 through6; masses',r3[-1].str(8),r6[-1].str(8))
c12,c14=rr(62,100),rr(83,100)
q5=step(A11,P.pad(r5,11),r6,5,c12)
A12=add(A11,q5,r6,c12)
assert check(A12,q5,5,7)[0]==85
q4r=P.pad(r4,13)
q4r[6]=r4[6]/2
q4r[12]=q4r[6]
A13=add(A12,q4r,P.pad(r5,12),e)
assert check(A13,q4r,4,7)[0]==85
q4=step(A13,q4r,P.pad(q5,13),4,c14)
A14=add(A13,q4,P.pad(q5,13),c14)
assert check(A14,q4,4,8)[0]==200

x=rr(47,100)
r3,q5=P.pad(r3,14),P.pad(q5,14)
v=10
# The projected Beta3 degree-seven row at the old unit will
# be killed by the bilinear product of the two fresh clock differences.
y=1-(4*(1-x)*q4[v]-20*q5[v])/nk((1-x)*r3[v]-4*q4[v])
for z0 in clock(A14):nk(z0-x);nk(z0-y)
nk(x-y);nk(x-1);nk(y-1)
s2=[(1-x)*(1-y)*q3-4*(2-x-y)*r4i+20*r5i for q3,r4i,r5i in zip(r3,q4,q5,strict=True)]
ck(s2[v]);s2[v]=Z
q3=[p/nk((c-x)*(c-y)) if i!=v else Z for i,(p,c) in enumerate(zip(s2,clock(A14),strict=True))]
r0=P.beta(0,3)-sum(q3,Z)
r1=P.beta(1,3)-P.dot(q3,clock(A14))
mass_y=(r1-x*r0)/nk(y-x);mass_x=r0-mass_y
q3 += [mass_x,mass_y]
s1=[v0*(c-y)for v0,c in zip(q3[:-1],clock(A14)+[x],strict=True)]
p5=[(1-y)*r4i-4*r5i for r4i,r5i in zip(q4,q5,strict=True)]
A15=add(A14,s1,p5,x)
A16=add(A15,q3,P.pad(q4,15),y)
assert check(A16,q3,3,9)[0]==486
print('Beta3 size9 width16; old unit coefficient literal zero, two fresh clocks:',x.str(7),y.str(9),'masses',mass_x.str(9),mass_y.str(9))
q2=[3*u/nk(1-c) if i!=v else Z for i,(u,c) in enumerate(zip(q3,clock(A16),strict=True))]
q2 += [P.beta(0,2)-sum(q2,Z)]
A17=add(A16,q2,q3,O)
n,b,c=check(A17,q2,2,10)
assert n==1205
print('Beta2 size10 width17; old unit zero and new unit mass:',q2[-1].str(9),'residual radii',b.str(6),c.str(6))

# Additional guards for the arbitrary-prefix veto.
F,U=P.engine(A17)
cs=clock(A17)
chain=(((),),)
dd=[d-c**3 for d,c in zip(U(chain),cs,strict=True)]
raw=(1,2,3,4,5)
for i,d in enumerate(dd):
    if i in raw:nk(d);nk(cs[i]-1)
    else:ck(d)
for i,j in ((1,2),(1,3),(1,5),(2,3),(2,5),(3,5)):nk(cs[i]-cs[j])
nk(dd[3]*dd[4]*(dd[4]-dd[3]))
assert all(ck(a-b)is not None for a,b in ((cs[3],cs[4]),(cs[10],O),(cs[16],O)))
up=U(((),)*4);ep=nk(2*up[3]+up[4]-3*(2*h)**5)
ef=[(u-v**5)/ep-H(v)for u,v in zip(up,cs,strict=True)]
for i,f in enumerate(ef):
    if i==16:nk(f)
    elif i not in raw:ck(f)
p0=list(map(Q,(0,5,-90,450,-825,495)))
g2=fun(p0,2)
assert g2!=0 and all(fun([0]*j+p0,3)==0 for j in range(4))
print('four literal nonunit rough groups; all active H deviations vanish except the new unit')
print('exact nonzero Jacobi Beta2 moment:',g2)
