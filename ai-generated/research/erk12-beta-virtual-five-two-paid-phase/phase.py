"""Two paid modes, a genuinely signed family, and a real ordinary flat endpoint."""
from two import *
from itertools import combinations

PE=QE/2
VQ=-QE/2
B20=Q(1,42)
D0=pol(HP,E)/(E-POLE)
UF=list(map(Q,['-1/2','-1','1/2']))
FIX2=list(map(Q,['6/25','49/50','19/20']))
PANEL=mul([-E,1],HP)
def family():
    def lc(x,i):return prod((x-u)/(UF[i]-u)for j,u in enumerate(UF)if i!=j)
    p=[QE*lc(Q(0),i)+VQ*lc(D0,i)for i in range(3)]
    assert all(p)
    m=[sum(a*u**j for a,u in zip(p,UF,strict=True))for j in range(3)]
    assert m==[PE,VQ*D0,VQ*D0**2] and m[0]*m[2]-m[1]**2
    return p
PF=family()
def invp():
    x=s.Symbol('X')
    R=sum(s.Rational(a)*x**j for j,a in enumerate(PANEL))
    P=s.invert((x-s.Rational(POLE))**2*(1-x),R,x)
    return [Q(str(x))for x in s.Poly(P,x).all_coeffs()[::-1]]
INV2=invp()
def lambda_prime(q):
    f=rem(mul(q,INV2),PANEL)
    return l1(f)-P0*f[0]-PE*pol(f,E)
LM=[lambda_prime([0]*j+[1])for j in range(14)]
def functional(f):
    assert len(f)<=len(LM)
    return sum(a*b for a,b in zip(f,LM))

def clock2(y):
    fixed=[y]+[y*0+q for q in FIX2]
    B=nod(fixed)
    h=[functional([0]*j+B)for j in range(10)]
    V=sol([[h[i+j]for j in range(5)]for i in range(5)],[-v for v in h[5:]])+[y*0+1]
    N=mul(B,V);Np=derivative(N)
    K=[sum(N[i+j+1]*LM[j]for j in range(len(N)-i-1))for i in range(9)]
    return fixed,B,V,N,Np,K
def b_at(u,Np,K):return (u-POLE)*(u-POLE)*pol(K,u)/pol(Np,u)
class L:
    """Exact separable quintic evaluation algebra."""
    V=None
    __slots__=('a',)
    def __init__(self,t=0):
        if isinstance(t,L):self.a=t.a
        elif isinstance(t,list):self.a=rem([F(a)for a in t],L.V)
        else:self.a=[F(t)]+[F(0)]*4
    def __bool__(a):return any(a.a)
    def __eq__(a,b):return a.a==L(b).a
    def __add__(a,b):return L([x+y for x,y in zip(a.a,L(b).a,strict=True)])
    __radd__=__add__
    def __neg__(a):return L([-x for x in a.a])
    def __sub__(a,b):return a+-L(b)
    def __rsub__(a,b):return L(b)+-a
    def __mul__(a,b):return L(mul(a.a,L(b).a))
    __rmul__=__mul__
    def __truediv__(a,b):
        b=L(b)
        if not any(b.a[1:]):return L([x/b.a[0]for x in a.a])
        M=[(b*L([0]*k+[1])).a for k in range(5)]
        return a*L(sol(list(map(list,zip(*M,strict=True))),[F(1)]+[F(0)]*4))
    def __rtruediv__(a,b):return L(b)/a
def trace(a):
    w=L.V[::-1];out=[F(5)]
    for k in range(1,5):out.append(-sum(w[i]*out[k-i]for i in range(1,k))-k*w[k])
    return dot(L(a).a,out)

def exact():
    y=field();A,coef,k,eta,xi=raw_base(y,F)
    fixed,B,V,N,Np,W=clock2(y)
    assert all(not functional([0]*j+N)for j in range(5))
    for q in fixed[1:]:
        A.append(pad(row(q,coef,k),len(A)))
    c=[sum(a,F(0))for a in A]
    Bf=[F(P0)]+[F(0)]*5+[F(v)/(1-E)for v in PF]+[F(0)]+[b_at(t,Np,W)for t in fixed]
    Pf=[b*(1-z)for b,z in zip(Bf,c,strict=True)]
    assert len(A)==len(c)==len(Bf)==14
    assert all(Bf[i]and Pf[i]for i in [0,6,7,8]+list(range(10,14)))
    L.V=V;t=L([0,1])
    wt=b_at(t,Np,W);pt=wt*(1-t)
    rr=row(t,coef,k)
    assert sum(rr,L(0))==t and wt/wt==1 and pt/pt==1
    # Ordinary terminal row on the 14 fixed donor columns and one
    # quintic-algebra tap function for the other five columns.
    d=[(Pf[j]-sum(Bf[i]*A[i][j]for i in range(j+1,14))
           -(trace(wt*rr[j]) if j<11 else 0))/B20 for j in range(14)]
    dvar=pt/B20
    assert sum(d,F(0))+trace(dvar)==1
    for k in range(12):
        assert dot(Bf,[pw(x,k)for x in c])+trace(wt*pw(t,k))+B20==Q(1,k+1)
    for k in range(11):
        assert dot(Pf,[pw(x,k)for x in c])+trace(pt*pw(t,k))==Q(1,(k+1)*(k+2))
    h0=[F(0)]*6+[F((E-POLE)*u)for u in UF]+[pol(HP,x)for x in c[9:]]
    h1=[F(0)]*6+[F(u)for u in UF]+[Hk(x)for x in c[9:]]
    hh=(pol(HP,t),Hk(t))
    for j in range(7):
        assert all(not (dot(Bf,[g*pw(x,j)for g,x in zip(h,c,strict=True)])+trace(wt*hh[k]*pw(t,j)))
                   for k,h in enumerate((h0,h1)))
        if j<=5:
            assert all(not (dot(Pf,[g*pw(x,j)for g,x in zip(h,c,strict=True)])+trace(pt*hh[k]*pw(t,j)))
                   for k,h in enumerate((h0,h1)))
    for i,j in ((0,0),(0,1),(1,1)):
        h=[(h0,h1)[i][k]*(h0,h1)[j][k]for k in range(14)]
        z=hh[i]*hh[j]
        assert not (dot(Pf,h)+trace(pt*z))
        assert all(not (dot(Bf,[g*pw(x,k)for g,x in zip(h,c,strict=True)])+trace(wt*z*pw(t,k)))for k in (0,1))
    print('Exact shared H/K phases: pure p11/b12 moment budgets and all linear and paired low moments.')
    return A,Pf,Bf,c,rr,pt,wt,t,d,dvar

def audit_real():
    y=yr()
    A,cols,k,_,_=raw_base(y,I,False)
    fixed,B,V,N,Np,W=clock2(y)
    refs=[I(0),bracket(HP,Q(84,1000),Q(86,1000)),
         bracket(HP,Q(265,1000),Q(267,1000)),I(E),
         bracket(HP,Q(734,1000),Q(735,1000)),bracket(HP,Q(915,1000),Q(916,1000))]
    assert all(pol(B,r).sign()==1 for r in refs)
    rv=[ibro(V,a.hi,b.lo,145)for a,b in zip(refs,refs[1:])]
    ord=fixed[:-1]+rv+[fixed[-1]]
    test=refs+[I(X0),I(POLE),I(1)]+ord
    assert all((a-b).sign()for i,a in enumerate(test)for b in test[i+1:])
    assert all(b_at(z,Np,W).sign()for z in ord)
    assert A[10][9].sign()
    for z in ord[1:]:A.append(pad(row(z,cols,k),len(A)))
    c=[sum(v,I(0))for v in A[:9]]+[I(X0)]+ord
    b=[I(P0)]+[I(0)]*5+[I(x/(1-E))for x in PF]+[I(0)]+[b_at(z,Np,W)for z in ord]
    p=[u*(1-x)for u,x in zip(b,c,strict=True)]
    d=6*sum(v*sum(a*pw(c[j],5)for j,a in enumerate(r))for v,r in zip(p,A,strict=True))-Q(1,56)
    assert d.sign()
    print('Five oriented ordinary roots:',*[t.show()for t in rv],flush=True)
    print('Oriented y and actual A[y,x]:',y.show(),A[10][9].show(),flush=True)
    print('Nonflat first-Beta-seven and ordinary-eight defects',d.show(),(7*d).show(),flush=True)
    return d

if __name__=='__main__':
    exact();audit_real()
