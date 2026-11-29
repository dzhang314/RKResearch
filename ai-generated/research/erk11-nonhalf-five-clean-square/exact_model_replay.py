"""Exact scalar five-clean geometry on one symmetric slice."""
from itertools import permutations
import sympy as sy
assert __debug__
K=sy.QQ.algebraic_field(sy.sqrt(1561494))
O=K.zero;E=K.one
q=lambda n,d=1:K.from_sympy(sy.Rational(n,d))
xlo=q(1,2)-K.unit*q(1,3894)
xhi=1-xlo
rm=q(-1);th=q(2)
Q=[q(7,2),q(3),q(-3)]

def linear(rows,n):
    m=[list(a) for a in rows]
    for i in range(n):
        j=next(j for j in range(i,len(m)) if m[j][i]!=O)
        m[i],m[j]=m[j],m[i]
        p=m[i][i]
        m[i]=[v/p for v in m[i]]
        for j,r in enumerate(m):
            if j!=i and r[i]!=O:
                v=r[i]
                m[j]=[a-v*b for a,b in zip(r,m[i])]
    assert all(all(v==O for v in r) for r in m[n:])
    return [v[-1] for v in m[:n]]
def Qx(v):return sum((u*v**i for i,u in enumerate(Q)),O)
def M(k):return sum((u/q(i+k+1) for i,u in enumerate(Q)),O)
def I(k,v):return sum((u*v**(i+k+1)/q(i+k+1) for i,u in enumerate(Q)),O)
def edgeModel(a,b):
    return sum((u*v/q(j+b+1)/q(i+a+j+b+2)
                for i,u in enumerate(Q) for j,v in enumerate(Q)),O)
assert I(1,rm)==O and I(0,E)-I(0,th)==I(1,E)-I(1,th)
X,Y,Z=sy.symbols('X Y Z')
QS=-3*X*X+3*X+sy.Rational(3,2)*Y*Y-2*Y
HS=X*(X-1)*(X-Y)*(X-1+Y)*(X-sy.Rational(1,2))*(X*X-X+Z)
Wt=66*(Y-1)*(21*Y**3-28*Y**2+9*Y-1)
Nm=198*Y**4-462*Y**3+363*Y**2-110*Y+12
def model_int(f,b=sy.S.One):
    P=sy.Poly(f,X)
    return sy.expand(sum(a*b**(k[0]+1)/(k[0]+1) for k,a in P.terms()))
assert model_int(QS*HS)==0
assert sy.expand(110880*model_int(X*QS*HS)-(Wt*Z-Nm))==0
assert model_int(X*QS,Y)==0
assert model_int((1-X)*QS)-model_int((1-X)*QS,1-Y)==0
print("Symmetric-family width and border moment identities verified over Q[Y,Z].")
for perm in permutations((xlo,q(1,2),xhi)):
    xs=(O,rm,*perm,th,E)
    d=linear([[v**k for v in xs]+[M(k)] for k in range(7)],7)
    assert all(sum((a*b**k for a,b in zip(d,xs)),O)==M(k) for k in (7,8))
    b=[a/Qx(v) for a,v in zip(d,xs)]
    M0=1-sum(b,O);M1=q(1,2)-sum((a*v for a,v in zip(b,xs)),O)
    M2=-(Q[0]*M0+Q[1]*M1)/Q[2]
    D=M0*M2-M1*M1
    assert all(z!=O for z in b) and D!=O
    edges=[(i,j) for i in range(7) for j in range(i)]
    R=[]
    for i,v in enumerate(xs):
        for n in (0,1):
            R.append([(xs[j]**n if i==ii else O) for ii,j in edges]+[d[i]*I(n,v)])
    for j,v in enumerate(xs):
        for n in (0,1):
            R.append([(xs[i]**n if j==jj else O) for i,jj in edges]+[d[j]*(I(n,E)-I(n,v))])
    for aa,bb in ((2,2),(2,3),(3,2)):
        R.append([xs[i]**aa*xs[j]**bb for i,j in edges]+[edgeModel(aa,bb)])
    C=linear(R,21)
    F=[sum((xs[j]**2*T for (ii,j),T in zip(edges,C) if ii==i),O)/d[i]-I(2,v)
       for i,v in enumerate(xs)]
    assert all(sum((u*v*xx**k for u,v,xx in zip(d,F,xs)),O)==O for k in range(4))
    f0=sum((u*v for u,v in zip(b,F)),O);f1=sum((u*v*xx for u,v,xx in zip(b,F,xs)),O)
    norm=D*sum((u*v*v for u,v in zip(b,F)),O)+M2*f0*f0-2*M1*f0*f1+M0*f1*f1
    assert norm!=O
    assert b[0]==q(17251,320600) and M0==q(-774,30437225)
    assert D==q(49923,54495568570625)
    Hprime=[sy.prod(v-w for j,w in enumerate(xs) if i!=j)
            for i,v in enumerate(xs)]
    r,s=xs[1],xs[2]
    A=-d[1]*Hprime[1]*I(2,r)/r
    B=d[2]*Hprime[2]*(r*I(1,s)-I(2,s))/s
    T=(B-A)/(s-r)
    assert F==[v*(A+(v-r)*T)/(dd*h) for v,dd,h in zip(xs,d,Hprime)]
    print("Exact edge system rank 21; barycentric defect agrees; square nonzero.")
