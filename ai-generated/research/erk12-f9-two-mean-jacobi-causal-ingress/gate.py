"""Exact primitive/pole gate for the existing rational rank-two-mean F9 head."""
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
from flint import fmpq as Q,fmpq_poly as P,arb,ctx
import os,sys,json
sys.set_int_max_str_digits(0)
here=Path(__file__).resolve().parent
repo=Path(os.environ.get("RK_RESEARCH_DIR",str(here.parent)))
source=repo/"erk12-f9-two-independent-sixth-means"
assert sha256((source/"MANIFEST.sha256").read_bytes()).hexdigest()=="1018331ba3581ae7481c5f5121867c5ea86a2a8bbe279b0d0fbdabd651b16278"
for line in (source/"MANIFEST.sha256").read_text().splitlines():
    h,f=line.split()
    assert sha256((source/f).read_bytes()).hexdigest()==h
raw=json.loads((source/"literal.json").read_text())
Az=[[F(z)for z in row]for row in raw["A"]]
Dz=[[F(z)for z in row]for row in raw["D"]]
c0=[sum(row)for row in Az]
assert c0[0]==0 and c0[7]==F(1,2) and c0[8]==1
cub=P([-7,55,-333,432])/432
fs=cub.factor()[1]
assert len(fs)==1 and fs[0][0].degree()==3
class K:
    __slots__=("v",)
    def __init__(self,x=0):
        self.v=x.v if isinstance(x,K)else (x if isinstance(x,P)else P([Q(str(F(x)))]))%cub
    def __bool__(x):return bool(x.v)
    def __eq__(x,y):return x.v==K(y).v
    def __add__(x,y):return K(x.v+K(y).v)
    __radd__=__add__
    def __neg__(x):return K(-x.v)
    def __sub__(x,y):return x+-K(y)
    def __rsub__(x,y):return K(y)+-x
    def __mul__(x,y):return K(x.v*K(y).v)
    __rmul__=__mul__
    def __truediv__(x,y):
        g,u,_=K(y).v.xgcd(cub)
        assert g==1
        return K(x.v*u)
    def __rtruediv__(x,y):return K(y)/x
    def __pow__(x,j):
        if j<0:return (1/x)**-j
        w=K(1)
        for _ in range(j):w=w*x
        return w
    def pack(x):return [str(q)for q in x.v.coeffs()]
Z,O,X=K(0),K(1),K(P([0,1]))
sig=K(F(1,2))
def mul(f,g):
    w=[Z]*(len(f)+len(g)-1)
    for i,a in enumerate(f):
        for j,b in enumerate(g):w[i+j]+=a*b
    return w
def jet(roots):
    q=[O]
    for r in roots:q=mul(q,[-r,O])
    return q
def hor(f,x):
    z=Z
    for a in reversed(f):z=z*x+a
    return z
def J(f):return [Z]+[a/(j+1)for j,a in enumerate(f)]
def integ(f):return sum((a/(j+1)for j,a in enumerate(f)),Z)
def tmark(f,j):
    for _ in range(j):f=mul(f,[O,-O])
    return f
def take(f,n):return list(f)+[Z]*(n-len(f))
K3=jet((Z,O,sig))
H=[mul([2*a for a in K3],list(map(K,f)))for f in ((-2,9),(32,-150,45))]
fstar=list(map(K,(F(7,2),F(-55,2),F(333,2),-216)))
P2=jet((sig,sig))
P4=mul(P2,P2)
for j,x in enumerate(P2):P4[j]-=K("5/22")*x
P4[0]+=K("5/528")
P5=mul([-sig,O],P4)
assert hor(P5,O)==K("1/132")
for j in range(5):assert not integ(mul(P5,[Z]*(j+1)+[O,-O]))
assert hor(J(H[1]),sig)==Z and hor(J(H[1]),O)==K("7/4")
assert [a-b for a,b in zip(J(H[1]),mul(K3,fstar),strict=True)]==[Z]+[231*a for a in P5]
assert not hor(fstar,X)
ctx.prec=350
def ab(x):return arb(Q(str(F(x))))
core0=[".604580440976750",".604580440976752"]
lo,hi=map(F,core0); g0=F(str(cub(Q(str(lo)))));g1=F(str(cub(Q(str(hi)))))
assert g0*g1<0
for _ in range(200):
    m=(lo+hi)/2;q=F(str(cub(Q(str(m)))))
    if g0*q<0:hi=m
    else:lo=m;g0=q
x1=arb(ab((lo+hi)/2),ab((hi-lo)/2))
def cb(x):
    v=arb(0)
    for a in reversed(x.pack()):v=v*x1+arb(Q(a))
    return v
assert 0 not in cb(K(cub.derivative()))
def det(A):
    B=[r[:]for r in A];N=len(B);ans=O
    for j in range(N):
        k=next((i for i in range(j,N)if B[i][j]),None)
        if k is None:return Z
        if k!=j:
            B[j],B[k]=B[k],B[j];ans=-ans
        q=B[j][j];ans*=q
        for i in range(j+1,N):
            if B[i][j]:
                g=B[i][j]/q
                for k in range(j+1,N):B[i][k]-=g*B[j][k]
    return ans
C=[[integ(tmark([Z]*i+K3,j))for i in range(4)] for j in range(1,6)] + [[hor(K3,X)*X**j for j in range(4)]]
rhs=[integ(tmark(J(H[0]),j))for j in range(1,6)]+[Z]
assert det([r[:]for r in C[:4]])
def quotient(f,x):
    f=f[:]
    g=[Z]*(len(f)-1)
    for j in reversed(range(len(g))):
        g[j]=f[j+1];f[j]+=x*g[j]
    return g,f[0]
def plus(f,g,t=O):
    n=max(len(f),len(g))
    return [(f[i]if i<len(f)else Z)+t*(g[i]if i<len(g)else Z)for i in range(n)]
def solve(A,B):
    A=[r+[s]for r,s in zip(A,B,strict=True)];n=len(A)
    for j in range(n):
        k=next((k for k in range(j,n)if A[k][j]),None)
        if k is None:raise ArithmeticError("rank")
        A[j],A[k]=A[k],A[j]
        d0=A[j][j];A[j]=[z/d0 for z in A[j]]
        for i in range(j+1,n):
            t=A[i][j];A[i]=plus(A[i],A[j],-t)
    x=[Z]*n
    for j in reversed(range(n)):
        x[j]=A[j][-1]-sum((a*b for a,b in zip(A[j][j+1:n],x[j+1:],strict=True)),Z)
    return x
def cauchy(zeta):
    zeta=K(zeta)
    p=[];g=[]
    for j in range(1,6):
        f=tmark(K3,j);q,r=quotient(f,zeta)
        p.append(integ(q));g.append(r)
    p.append(hor(K3,X)/(X-zeta));g.append(Z)
    d0=det([a+[b,c]for a,b,c in zip(C,p,rhs,strict=True)])
    d1=det([a+[b,c]for a,b,c in zip(C,g,rhs,strict=True)])
    if not d1:raise ArithmeticError("cauchy denom")
    G=-d0/d1
    CC=[a+[b+G*c]for a,b,c in zip(C,p,g,strict=True)]
    v=solve(CC[:5],rhs[:5])
    assert sum((x*y for x,y in zip(CC[5],v,strict=True)),Z)==0
    g1=plus(mul(v[:4],[-zeta,O]),[v[4]])
    g2=mul(fstar,[-zeta,O])
    D=plus([d*hor(H[1],X)for d in g1],g2,-hor(H[0],X))
    P3,zero=quotient(D,X)
    assert not zero
    return G,P3,v
zeta=K("3/25")
G,P3,v=cauchy(zeta)
def Pval(f,x):
    v=arb(0)
    for u in reversed(f):v=v*x+u
    return v
def bounds(f,a,b):
    a,b=F(a),F(b)
    u,w=ab(a),ab(b)
    zz=arb(ab((a+b)/2),ab((b-a)/2))
    assert Pval(f,u)*Pval(f,w)<0
    assert not Pval([j*k for j,k in enumerate(f)if j],zz).contains(0)
    return zz
x2=bounds(list(map(cb,P3)),"0.21806699090058","0.21806699090060")
# Refine x2 for all directed products.
lo,hi=map(F,("0.21806699090058","0.21806699090060"))
Flo=Pval(list(map(cb,P3)),ab(lo))
for _ in range(130):
    mid=(lo+hi)/2
    f=Pval(list(map(cb,P3)),ab(mid))
    if f<0 and Flo>0 or f>0 and Flo<0:hi=mid
    elif f<0 or f>0:lo=mid;Flo=f
    else:break
x2=arb(ab((lo+hi)/2),ab((hi-lo)/2))
assert x2.rad()<ab("1e-50") and len(P3)==4

z=arb(0);o=arb(1);za=cb(zeta)
def mulball(f,g):
    h=[z]*(len(f)+len(g)-1)
    for j,a in enumerate(f):
        for i,b in enumerate(g):h[i+j]+=a*b
    return h
def jetball(x):
    w=[o]
    for v in x:w=mulball(w,[-v,o])
    return w
def intb(f):return sum((v/(i+1)for i,v in enumerate(f)),z)
def divb(f,x):
    a=f[:];b=[z]*(len(f)-1)
    for j in reversed(range(len(b))):
        b[j]=a[j+1];a[j]+=x*b[j]
    return b,a[0]
xraw=[x1,x2]+[ab(q)for q in ("0.31","0.36","0.41","0.77")]
S0=jetball([z,o,ab("1/2"),*xraw])
rows=[]
for j in range(3):
    f=[z]*j+S0
    p,s0=divb(f,za)
    rows.append([intb(f),intb(p)+cb(G)*s0])
c,b,a=rows
D=b[1]*c[0]-b[0]*c[1]
assert abs(D)>ab("1e-9")
sumxy=(a[1]*c[0]-a[0]*c[1])/D
prodxy=(b[0]*a[1]-b[1]*a[0])/D
delta=sumxy*sumxy-4*prodxy
assert delta>ab(".7")
xraw += [(sumxy-delta.sqrt())/2,(sumxy+delta.sqrt())/2]
nodes=[z,o,ab("1/2"),*xraw]
assert all(abs(t-u)>ab(".044")for i,t in enumerate(nodes+[za])for u in (nodes+[za])[:i])
L=[]
for i,x in enumerate(nodes):
    a=jetball(nodes[:i]+nodes[i+1:])
    d0=Pval(a,x);assert not d0.contains(0)
    L.append(intb(a)/d0)
assert all(abs(v)>ab(".019")for v in L)
la=L[3:]+[ab("1/8")]
r=ab("1/5");t=o-r
assert c0[2]==F(1,5)
Xvals=xraw+[o];Ts=[o-x for x in Xvals]
def dd(a,b):return sum((x*y for x,y in zip(a,b,strict=True)),z)
def eq(a,b):
    z1=a-b
    assert z1.contains(0)and abs(z1)<ab("1e-32"),z1
for j in range(12):eq(dd(L,[x**j for x in nodes]),o/(j+1))
eq(dd(L,[o/(x-za)for x in nodes]),cb(G))
def ph(k,x):return Pval(list(map(cb,k)),x)
Kvals=[ph(K3,x)for x in xraw]
E=[list(map(lambda x:ph(h,x),Xvals))for h in H]
U=[[k*(ph(v[:4],x)+cb(v[4])/(x-za)) for k,x in zip(Kvals,xraw,strict=True)],
   [k*ph(fstar,x)for k,x in zip(Kvals,xraw,strict=True)]]
for h,u in zip(H,U,strict=True):
    u.append((cb(integ(J(h)))-dd(la[:8],u))/la[8])
    for j in range(6):eq(dd([w*x**j for w,x in zip(la,Ts,strict=True)],u),cb(integ(tmark(J(h),j))))
    eq(u[0],z)
eq(U[0][1]*E[1][0],U[1][1]*E[0][0])
e00,e01=E[0][:2];e10,e11=E[1][:2]
D2=e00*e11-e01*e10
assert abs(D2)>ab(".00001") and not e00.contains(0)
def nu0(x):
    return (x-za)/(ph(K3,x)*Pval(jetball([y for y in xraw if y is not x]),x))
nu_shape=[nu0(x)for x in xraw]
kon=la[7]*Ts[7]**2/(2*t*nu_shape[7])
nu=[kon*a for a in nu_shape]+[z]
for u in U:
    for j in range(3):eq(dd([x*y**j for x,y in zip(nu,Ts,strict=True)],u),z)
for i in range(6):eq(dd(nu,[ph([Z]*i+K3,x)for x in Xvals]),z)
if __name__=="__main__":
    print("Real strict first two clean clocks",x1.str(22),x2.str(22),"with guarded true two-source donor determinant")
    print("Live exact two-equation nodal/Cauchy determinant > 1e-9, pair discriminant > .7")
    print("Eight actual off-contact raw sites, pole/clock separation > .044 and scalar masses > .019")
    print("Both original h6 inputs: all six marked imaging rows, three nu marks and first two strict causal rows")
