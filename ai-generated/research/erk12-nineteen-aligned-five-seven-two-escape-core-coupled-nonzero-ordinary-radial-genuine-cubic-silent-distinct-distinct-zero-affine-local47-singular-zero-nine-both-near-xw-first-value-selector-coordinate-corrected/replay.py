PINS=[["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-nine-near-two-rank-and-both","f203a5f8810cc76fa4775b1a3b2ba671d360de9add9d2f3e242e64f53003d658"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-nine-tenth-second-square","f05d79f64a7307c5f3d7a8da8954825c11674e3ef152a4b4e4f98f042369bdcd"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-nine-simple-near-upper-exit","65ec04a7713b653b95e428fc23f50e504b3e3ed42e60fdb36113dc367d60b38f"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-nine-unlinked-near-two-newton","970c5d125291c8230302afc9450ab63c2534e6cd8efb8eb5fe1f4b844ac38c56"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-nine-eleventh-repaired-lower","5e6d95119dde54c118c5582c0aef0f47ffa224e609f776270b1431e4cc854e43"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-nine-simple-pair-upper-exit","23926f18627dbf5c83a04c86cff0012f012a6fcbf96d6b1dbef112921f9c6830"]]

from pathlib import Path
from hashlib import sha256
from contextlib import redirect_stdout
from io import StringIO
from itertools import permutations
import sys
import signal

def deadline(sig, frame):
    raise SystemExit('static 20-second selector cap')
signal.signal(signal.SIGALRM,deadline)
signal.setitimer(signal.ITIMER_REAL,20)

base=Path(sys.argv[1]) if len(sys.argv)==2 else Path(__file__).resolve().parent.parent
assert len(sys.argv)<=2
for name,hash_ in PINS:
    mf=(base/name/'SHA256SUMS').read_bytes()
    assert sha256(mf).hexdigest()==hash_, name
    for entry in mf.decode().splitlines():
        expected,relative=entry.split('  ',1)
        assert sha256((base/name/relative).read_bytes()).hexdigest()==expected, (name,relative)
f=base/PINS[1][0]/'replay.py'
assert sha256(f.read_bytes()).hexdigest()=='ddeaf3bd7d8bf39b7c2f20cc051c3099cab2cd2e1942847820f9498d016860e9'
old={'__file__':str(f)}
buf=StringIO()
with redirect_stdout(buf):
    exec(compile(f.read_text(),str(f),'exec'),old)
assert buf.getvalue()==(f.parent/'replay.expected.txt').read_text()

p=47
cap=3
class J:
    def __init__(self,*a):
        assert 1<=len(a)<=cap
        self.a=tuple(int(k)%p for k in a)
    def __getitem__(self,i):
        return self.a[i]
    def prec(self):
        return len(self.a)
    def low(self,n):
        assert self.prec()>=n and n>=1
        return J(*self.a[:n])
    def val(self):
        return next((i for i,x in enumerate(self.a) if x!=0),self.prec())
    def drop(self,n):
        assert self.prec()>n and self.val()>=n
        return J(*self.a[n:])
    def __neg__(self):
        return J(*(-x for x in self.a))
    def __add__(self,b):
        if isinstance(b,Poly):
            return NotImplemented
        b=j(b)
        return J(*(x+y for x,y in zip(self.a,b.a)))
    __radd__=__add__
    def __sub__(self,b):
        if isinstance(b,Poly):
            return NotImplemented
        return self+-j(b)
    def __rsub__(self,b):
        if isinstance(b,Poly):
            return NotImplemented
        return j(b)+-self
    def __mul__(self,b):
        if isinstance(b,Poly):
            return NotImplemented
        b=j(b)
        n=min(cap,self.prec()+b.val(),b.prec()+self.val())
        return J(*(sum(self[k]*b[i-k] for k in range(i+1)
                       if k<self.prec() and i-k<b.prec()) for i in range(n)))
    __rmul__=__mul__
    def __truediv__(self,b):
        b=j(b)
        assert b[0]!=0
        inv=pow(b[0],-1,p)
        n=min(cap,self.prec(),b.prec()+self.val())
        c=[]
        for i in range(n):
            assert all(c[i-k]==0 for k in range(b.prec(),i+1))
            c.append((self[i]-sum(c[i-k]*b[k] for k in range(1,min(i+1,b.prec()))))*inv%p)
        return J(*c)
    def __rtruediv__(self,b):
        return j(b)/self
    def __pow__(self,n):
        assert isinstance(n,int) and n>=0
        c=j(1)
        for _ in range(n):c=c*self
        return c

def j(a):
    return a if isinstance(a,J) else J(a,0,0)

class Poly:
    def __init__(self,*a):
        a=list(map(j,a))
        while a and a[-1].prec()==cap and a[-1].val()==cap:
            a.pop()
        self.a=tuple(a)
    def co(self,i):
        return self.a[i] if i<len(self.a) else j(0)
    def __neg__(self):
        return Poly(*(-a for a in self.a))
    def __add__(self,b):
        b=pol(b)
        return Poly(*(self.co(i)+b.co(i) for i in range(max(len(self.a),len(b.a)))))
    __radd__=__add__
    def __sub__(self,b):
        return self+-pol(b)
    def __rsub__(self,b):
        return pol(b)+-self
    def __mul__(self,b):
        b=pol(b)
        if not (self.a and b.a): return Poly()
        a=[j(0)]*(len(self.a)+len(b.a)-1)
        for u,x in enumerate(self.a):
            for v,y in enumerate(b.a):
                a[u+v]=a[u+v]+x*y
        return Poly(*a)
    __rmul__=__mul__
    def __truediv__(self,b):
        return Poly(*(x/j(b) for x in self.a))
    def __pow__(self,n):
        assert isinstance(n,int) and n>=0
        out=pol(1)
        for _ in range(n):out=out*self
        return out
    def at_delta(self,v):
        v=j(v)
        o=j(0)
        for c in reversed(self.a):o=o*v+c
        return o
    def at_x(self,v):
        return self.at_delta(j(v)-2)
    def low(self,n):
        return Poly(*(x.low(n) for x in self.a))
    def red(self,n):
        assert all(a[0]==0 for a in self.a[n:])
        return [self.co(k)[0] for k in range(n)]
    def qr(self,m):
        a=list(self.a)
        k=len(m.a)-1
        assert k>=1 and m.a[-1].a==(1,0,0)
        q=[j(0)]*max(0,len(a)-k)
        while len(a)>k:
            b=a.pop()
            i=len(a)-k
            q[i]=b
            for u,c in enumerate(m.a[:-1]):
                a[i+u]=a[i+u]-c*b
        return Poly(*q),Poly(*a)
    def quo(self,m,n):
        q,r=self.qr(m)
        assert all(a.prec()>=n and a.val()>=n for a in r.a)
        return q
    def rem(self,m):
        return self.qr(m)[1]

def pol(x):
    return x if isinstance(x,Poly) else Poly(x)
def linear(c,a):
    return sum((x*y for x,y in zip(a,c)),j(0))

def solve(M,b,n):
    assert len(M)==len(b) and all(len(r)==len(b) for r in M)
    a=[[j(s).low(n) for s in row+[v]] for row,v in zip(M,b)]
    k=len(b)
    for i in range(k):
        u=next((u for u in range(i,k) if a[u][i][0]!=0),None)
        assert u is not None, ('nonunit original frame',i)
        a[u],a[i]=a[i],a[u]
        q=a[i][i]
        a[i]=[v/q for v in a[i]]
        for u in range(k):
            if u!=i:
                q=a[u][i]
                a[u]=[v-q*w for v,w in zip(a[u],a[i])]
    assert all(a[u][v].a[:n]==((int(u==v),)+(0,)*(n-1))
               for u in range(k) for v in range(k))
    return [a[u][-1] for u in range(k)]

def det(A):
    n=len(A)
    s=Poly()
    for q in permutations(range(n)):
        z=pol((-1)**sum(u>v for i,u in enumerate(q) for v in q[i+1:]))
        for i,h in enumerate(q):z=z*A[i][h]
        s=s+z
    return s

def from_old(name,n):
    return J(*(old[name][i] for i in range(n)))

d=Poly(0,1)
x=d+2
assert (x.at_x(j(2))[0],d.at_x(j(2))[0],x.at_x(j(29))[0])==(2,0,29)
t=J(0,1,0)
AA,BB,kap,e,jj=(from_old(k,3) for k in ('A','B','k','e','j'))
Y,y,z=from_old('X',3),from_old('y',3),from_old('z',2)
VY,Vy,Vz=from_old('V',2),from_old('Vy',2),from_old('Vz',2)
assert (Y.a,y.a,z.a[:1],VY.a,Vy.a,Vz.a[:1])==((2,0,33),(2,35,24),(29,),(43,12),(44,8),(44,))
# Do not take a second coefficient of either near physical head.
assert Vy.prec()==VY.prec()==2

def d5(u):return 132*u**5-330*u**4+300*u**3-120*u*u+20*u-1
P=-4*d5(x*t)/(3*AA)
m=pol(j(1)/3)+d*((AA+4*BB)/(3*AA))+(x-1)*d*kap
D=-3*x+pol((16*BB-5*AA)/AA)+12*(x-1)*kap
N=(12*P+x**3*(3*x*x-15*x+20)).quo(d,3)
Q=x*x-x*e+jj
def f0(x):return -x*x*(x-2)
def wh(x):return x*x*(x-1)*(3*x-7)/3
def w0(x,v):return (-x**3*(3*x*x-15*x+20)+(14-3*x*x-3*x)*v)/12
def bb(x,v):return [x,x*x,x**3,v,x**4+(x-1)*v/5]
def gg(x,v):return [(x*x-v)/2,(x**3-v)/3,(x**4+(x-2)*v)/4,(1-x)*v,(x**5+v*(x*x+x-3))/5]
def firstframe(T):
    a,b,c=(T(j(1),j(1),j(0)),T(j(2),j(-4),j(0)),T(j(2),j(0),-j(4)/3))
    q=(T(x,f0(x),wh(x))-pol(c)).quo(d,3).rem(Q)
    return [a,b,c,q.co(0),q.co(1)]
five=[firstframe(lambda a,v,w,h=h:bb(a,v)[h]) for h in range(5)]
five=[list(row) for row in zip(*five)]
Tin=[lambda X,V,W:X**5,lambda X,V,W:X*X*V,lambda X,V,W:W]
drv=lambda X,V,W:(X-1)*V
TXW=lambda X,V,W:X*W
fs=[solve(five,firstframe(T),3) for T in [*Tin,drv,TXW]]
fitD=fs[3]
def defect(T,F,X,V,W):return T(X,V,W)-linear(F,bb(X,V))
Wz=P.at_x(z)-m.at_x(z)*Vz
def donor_polys(T,F,l0):
    def df(v):
        return defect(T,F,x,v,P-m*v)-l0*defect(drv,fitD,x,v,P-m*v)
    return df(j(0)).quo(d,3),(df(j(1))-df(j(0))).quo(d,3)
def donors(T,F,l0):
    p,q=donor_polys(T,F,l0)
    assert p.co(0)[0]==0
    py,pY=p.at_x(y),p.at_x(Y)
    qy,qY=q.at_x(y),q.at_x(Y)
    assert py[0]==pY[0]==0
    sy=py/Vy+qy
    difference=pY/VY-py/Vy+(qY-qy)
    assert sy.prec()>=2 and difference.prec()==3
    return sy.low(2),defect(T,F,z,Vz,Wz)-l0*defect(drv,fitD,z,Vz,Wz),difference.drop(1)
lzero=(-1,3,0)
DC=[donors(T,F,l0) for T,F,l0 in zip(Tin,fs,lzero)]
DC.append((15*(j(1)-f0(y)/Vy),15*(z-2)*(Vz-f0(z)),
           (15*(j(1)-f0(Y)/VY)-15*(j(1)-f0(y)/Vy)).drop(1)))
assert [a[0] for a,b,c in DC]==[23,25,22,15]
assert [c[0] for a,b,c in DC]==[14,29,26,42]
UT=donors(TXW,fs[4],0)
assert [u[0] for u in UT]==[8,0,8]

xx=(x*x).rem(Q)
xd=(x*x*d).rem(Q)
xi=Poly(*solve([[xx.co(0),xd.co(0)],[xx.co(1),xd.co(1)]],[j(1),j(0)],2))
assert all((a.low(2).val()==2) for a in (x*x*xi-1).rem(Q).a)
G=-(x-1)*(3*x-7)/3
def features_at(v):
    return [v**k for k in range(4)]

def head_constant(i,F,l0):
    ss=lambda u:u**6/6 if i==0 else u*0
    Vraw=lambda X,V,W:linear(F,gg(X,V))-ss(X)-l0*W
    v1=Vraw(j(1),j(1),j(0))
    v2=Vraw(j(2),j(-4),j(0))/(-4)
    FH=(-(Vraw(x,f0(x),wh(x))).quo(d,2)*xi).rem(Q)
    GH=G.rem(Q)
    basis=[(d**k).rem(Q) for k in range(4)]
    a1=features_at(j(-1))+[j(0)]
    a2=features_at(j(0))+[j(0)]
    h0=[q.co(0) for q in basis]+[GH.co(0)]
    h1=[q.co(1) for q in basis]+[GH.co(1)]
    az=features_at(z-2)+[(z-2)*Wz/Vz]
    data=[v1,v2,FH.co(0),FH.co(1),Vraw(z,Vz,w0(z,Vz))/Vz]
    sol=solve([a1,a2,h0,h1,az],data,2)
    pl,el=Poly(*sol[:4]),sol[4]
    assert el[0]==[0,0,1][i]
    def row(v):
        return Vraw(x,v,w0(x,v))-pl*v-d*(P-m*v)*el
    a=row(j(0)).quo(d,2)
    b=(row(j(1))-row(j(0))).quo(d,2)
    return b,a
HC=[head_constant(i,F,l0) for i,(F,l0) in enumerate(zip(fs,lzero))]
HC.append((D,-N))
M=[[b,*[pol(v) for v in row]] for (b,a),row in zip(HC,DC)]
I=det(M)
def cof(k):
    return det([[(-HC[u][1] if v==k else m) for v,m in enumerate(row)]
                for u,row in enumerate(M)])
H,Hj=cof(0),[cof(k) for k in (1,2,3)]
assert I.red(3)==[0,18,5] and H.red(6)==[0,0,0,0,45,11]
for psi in (I,H,*Hj):
    assert all(s.prec()>=2 for s in psi.a)
assert I.co(0)[1]==10 and H.co(0)[1]==7 and H.co(1)[1]==46 and H.co(2)[1]==0
print('paid lower center and divided jets',I.red(3),H.red(6),
      [I.co(0)[1],H.co(0)[1],H.co(1)[1],H.co(2)[1]],flush=True)

Jpoly=linear(fs[4],gg(x,j(0)))
dp,dq=donor_polys(TXW,fs[4],0)
# Factor before substitution; the genuine delta multiplies the head
# whose second t coefficient is intentionally unavailable.
dNear=(y-2)*(dp.at_x(y)+dq.at_x(y)*Vy)
dFar=(z-2)*(dp.at_x(z)+dq.at_x(z)*Vz)
assert dNear.prec()==3
dvN=(N.at_x(Y)-D.at_x(Y)*VY).drop(1)
near_delta=5*(y-2).drop(1)*(Vy-f0(y))/4
far_delta=5*(z-2)*(Vz-f0(z))/4
YR= (dvN*(z-Y)*dNear.drop(1)/(12*(z-y)*near_delta*VY)
     +dvN*(Y-y)*dFar/(12*(z-y)*far_delta*VY))
assert YR[0]==32

def frame8(S,B,extra):
    s0,b0=S.co(0),B.co(0)
    h=((S+f0(x)*B-s0).quo(d,3)).rem(Q)
    Mh=h.co(0)+4*b0
    sd=(S-s0).quo(d,3)
    bd=(B-b0).quo(d,3)
    def R(v,V):
        a=sd.at_x(v)-Mh
        assert a[0]==0
        # The numerator is O(t) by the exact filled/harmonic confluence.
        return bd.at_x(v)+a/V
    ry,rY=R(y,Vy),R(Y,VY)
    assert ry.prec()==rY.prec()==3
    m=(rY-ry).drop(1)+extra
    return [S.at_x(j(1))+B.at_x(j(1)),s0,b0,h.co(0),h.co(1),ry,S.at_x(z)+B.at_x(z)*Vz,m]
psi=x**3-9*x**4*t+27*x**5*t*t-33*x**6*t**3+99*x**7*t**4/7
cols=[frame8(P*x**k,Poly(),j(0)) for k in range(3)]
cols.append(frame8(psi,Poly(),j(0)))
cols.extend(frame8(Poly(),d**k,j(0)) for k in range(5))
frame=[list(row) for row in zip(*cols[:8])]
u0=solve(frame,[-u for u in cols[-1]],2)+[j(1)]
v0=solve(frame,frame8(Jpoly,Poly(),YR),2)+[j(0)]
def SB(a):
    return linear(a[:4],[P,P*x,P*x*x,psi]),linear(a[4:],[d**k for k in range(5)])
S0,B0=SB(u0)
S,B=SB(v0)
Pi=d*(x-1)*Q*(x-y)*(x-z)*(x-Y)
num0=I*S0+H*B0
num=I*(S-Jpoly)+H*B-d*linear(UT,Hj)
p0=num0.quo(Pi,2)
PT=num.quo(Pi,2)
assert all(a.prec()>=2 and a.val()>=2 for a in p0.a[3:]+PT.a[3:])
assert p0.red(3)==[0,45,11] and PT.co(0)[0]==0 and PT.at_x(j(15))[0]==24
lam=(-PT.co(1)[0]*pow(45,-1,47))%47
value=(PT.co(0)[1]+lam*p0.co(0)[1])%47
print('paid upper residue p0, P_XW and old actual RHS',p0.red(3),PT.red(3),YR[0],flush=True)
print('first true XW value jet, lambda residue, necessary comparison',
      PT.co(0)[1],p0.co(0)[1],lam,value,12,flush=True)
