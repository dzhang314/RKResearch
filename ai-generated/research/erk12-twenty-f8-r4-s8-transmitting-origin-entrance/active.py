"""Exact scalar bracket and literal active-origin (no forward fold) order-ten sample."""
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path
import sys
ROOT=Path(__file__).resolve().parent.parent
rb=run_path(str(ROOT/'erk12-twenty-f8-r4-s9-two-mode-entrance'/'entrance.py'))
R,J,old,forward,nodal,ev,ip,dot,act,solve,pad,sc,add,sub=(rb[x]for x in
    ('R','J','old','forward','nodal','ev','ip','dot','act','solve','pad','sc','add','sub'))

class AD:
    __slots__=('x','d')
    def __init__(self,x,d=0):self.x,self.d=R.co(x),R.co(d)
    @staticmethod
    def co(v):return v if isinstance(v,AD)else AD(v)
    def __add__(a,b):
        b=AD.co(b);return AD(a.x+b.x,a.d+b.d)
    __radd__=__add__
    def __neg__(a):return AD(-a.x,-a.d)
    def __sub__(a,b):return a+-AD.co(b)
    def __rsub__(a,b):return AD.co(b)+-a
    def __mul__(a,b):
        b=AD.co(b);return AD(a.x*b.x,a.d*b.x+a.x*b.d)
    __rmul__=__mul__
    def __truediv__(a,b):
        b=AD.co(b);return AD(a.x/b.x,(a.d*b.x-a.x*b.d)/(b.x*b.x))
    def __rtruediv__(a,b):return AD.co(b)/a
    def __pow__(a,j):
        n=AD(1)
        for _ in range(j):n=n*a
        return n

A=F("-0.06269616040854433317104817051202")
B=F("-0.06269616040854433317104817051200")
J6,J7=J(6),J(7)
windows=[(F(i,1000),F(j,1000))for i,j in
         [(59,60),(188,189),(365,367),(562,564),(747,749),(892,894),(979,980)]]
def p(alpha,y):
    return ev(J7,y)+ev(J6,y)*alpha
def roots(alpha):
    Y=[]
    for a,b in windows:
        v=p(alpha,a);assert v*p(alpha,b)<0
        for _ in range(133):
            m=(a+b)/2;w=p(alpha,m);assert w
            if v*w>0:a,v=m,w
            else:b=m
        Y.append((a,b))
    return Y
def gate(Y):
    l,t,h=(Y[i]for i in (2,4,3))
    Rv=lambda x:ev(J6,x)/(1-x)
    r=Rv(t)/Rv(l)
    ib=lambda q:q**3/3-h*q*q/2
    ig=lambda q:q*q*(q-h)**2/4
    return (l-h/2)*(ib(t)-r*ib(l))-(ig(t)-r*ig(l))
def certificate():
    for n,q in [(6,J6),(7,J7)]:
        assert q[-1]==1 and all(sum(v/(i+j+2)for i,v in enumerate(q))==0 for j in range(n))
    rootsA,rootsB=roots(A),roots(B)
    Fa,Fb=(gate([R(a,b)for a,b in U])for U in (rootsA,rootsB))
    assert Fa.sign()==1 and Fb.sign()==-1
    U=[R(min(a,c)-F(1,10**42),max(b,d)+F(1,10**42))
               for (a,b),(c,d) in zip(rootsA,rootsB,strict=True)]
    assert all(0<x.l<x.u<1 and p(A,x.l)*p(A,x.u)<0 and
               p(B,x.l)*p(A,x.l)>0 and p(B,x.u)*p(A,x.u)>0 for x in U)
    assert all(x.u<y.l for x,y in zip(U,U[1:]))
    AL=R(A,B)
    dq=lambda x:ev([i*v for i,v in enumerate(J7)if i],x)+AL*ev([i*v for i,v in enumerate(J6)if i],x)
    der=[-ev(J6,x)/dq(x)for x in U]
    Dx=gate([AD(x,d)for x,d in zip(U,der,strict=True)]).d
    assert -F(29,1000)<Dx.l<Dx.u<-F(27,1000)
    Y=[R(0),*U]
    weights=[]
    for i,y in enumerate(Y):
        P=nodal(v for j,v in enumerate(Y)if j!=i)
        weights.append(ev(ip(P),1)/ev(P,y))
    assert all(x.l>F(1,100)for x in weights)
    Rv=[R(0)]+[ev(J6,x)/(1-x)for x in U]
    assert all(x.sign()for x in Rv[1:])
    print('exact rational signs and uniform nonzero derivative for original first-pair gate:',Fa,Fb,Dx)
    return Y,weights,Rv

def taps(Y,Rv,so,Rho):
    b=nodal([0,Y[Rho]])
    g=nodal([0,Y[Rho],Y[Rho]/2])
    l,t=so[:2]
    delta=lambda v,i:-ev(ip(v),Y[l])*Rv[i]/Rv[l] if i else -ev(ip(v),Y[l])
    a=(ev(ip(b),Y[t])+delta(b,t))/ev(b,Y[l])
    B=[[ev(f,Y[i])for i in (l,t)]for f in (b,g)]
    assert (B[0][0]*B[1][1]-B[0][1]*B[1][0]).sign()
    A=[[R(0)]*8 for i in range(8)];A[1][0]=a
    for j,i in enumerate(so[2:],2):
        h=[[ev(ip(f),Y[i])+delta(f,i)]for f in (b,g)]
        q=solve(B,h)
        A[j][0],A[j][1]=q[0][0],q[1][0]
    # Original extra tap from the retained actual scalar origin. Evaluation v(0)=0 on V3.
    assert so[2]==0
    A[3][2]=R(F(1,10))
    echo=A[3][2]*delta(g,0)
    assert echo.sign()
    print('genuine proportional cubic origin value and actual transmitted contribution:',
          delta(g,0),echo)
    return A

def physical(Y,w,so,labels,L,D,gamma):
    W=[R(1)]*4+[R(-1)]*4+[w[i]for i in so]
    A=L+[pad(v,4+i,R(0))for i,v in enumerate(L)]
    fput=lambda D,x,k:[dot([x**(i+k)/(i+1 if k else 1)for i in range(len(D))],p)
                for p in zip(*D,strict=True)]
    def observe(j):
        out=pad(sc(fput(D,Y[j],0),-1),16,R(0))
        out[8+so.index(j)]=R(1)
        for i,l in enumerate(labels):
            if l==j:out[i]+=1/w[j];out[4+i]-=1/w[j]
        return out
    for i,l in enumerate(so):
        row=pad(fput(D,Y[l],1),16,R(0))
        for j in range(i):row=add(row,sc(observe(so[j]),gamma[i][j]))
        assert all(v.l==v.u==0 for v in row[len(A):])
        A.append(row[:len(A)])
    C0=[Y[i]for i in labels]*2+[Y[i]for i in so]
    FF,DD=forward()
    P=[[R(x)for x in row]for row in FF]
    E=[[R(x)for x in row]for row in DD]
    C=[R(sum(row))for row in FF]
    clocks=[]
    for i in range(15,-1,-1):
        x=1-C0[i]
        out=[W[j]*A[j][i]/W[i]for j in range(15,i,-1)]
        q=fput(E,x,1)
        for z,u in zip(out,clocks,strict=True):q=add(q,sc(fput(E,u,0),-z))
        P.append(q+out);C.append(x);clocks.append(x)
    raw=lambda j:8+15-j
    alias={raw(4+i):raw(8+so.index(l))for i,l in enumerate(labels)}
    keep=[i for i in range(24)if i not in alias]
    assert len(P)==24 and len(alias)==4 and len(keep)==20
    def fold(x):
        q=pad(x,24,R(0))
        return [q[i]+sum((q[j]for j,k in alias.items()if k==i),R(0))for i in keep]
    PP=[fold(P[i])for i in keep];BW=fold([R(0)]*8+list(reversed(W)))
    CC=[C[i]for i in keep]
    for i,row in enumerate(PP):
        assert all(v.l==v.u==0 for v in row[i:])
        for j in range(i):
            if (CC[i]-CC[j]).sign():continue
            assert any(v.sign()for v in sub(row,PP[j])),(i,j)
    i0=keep.index(raw(8+so.index(0)));jd=keep.index(raw(8+3))
    assert i0!=7 and CC[i0].l==CC[i0].u==1
    assert PP[7][jd].l==PP[7][jd].u==0 and PP[i0][jd].sign()
    print('nonzero true transmitted transposed coefficient separates both actual clock-one rows:',PP[i0][jd])
    return PP,BW,CC

def run():
    Y,w,Rv=certificate()
    so=(3,5,0,1,2,4,6,7)
    rho=4
    labels=[0,1,2,rho]
    L,D,_,_=old(*(Y[i]for i in labels[1:]))
    gam=taps(Y,Rv,so,rho)
    A,b,c=physical(Y,w,so,labels,L,D,gam)
    T=dot(b,[x**4*v for x,v in zip(c,act(A,[x**5 for x in c]),strict=True)])-F(1,66)
    assert F(49567661,10**14)<T.l<T.u<F(49567663,10**14)
    print('24 to 20 strictly explicit literal rows, exactly four old folds and no forward fold')
    print('original size-11 four-leaf/six-bush residual:',T)
    print('PASS: genuine active-origin order 10, not ordinary order 11')
    return A,b,c
if __name__=='__main__':run()
