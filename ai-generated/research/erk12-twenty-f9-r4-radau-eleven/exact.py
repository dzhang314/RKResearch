"""Exact root definitions and outward rational-preconditioned fixed-point check."""
from pathlib import Path
from fractions import Fraction
import json
from flint import arb,ctx,fmpq
ctx.prec=576
Z,O=arb(0),arb(1)
P=O/2
ORDER=(3,2,0,5,6,4,1)
IDX=[i for i in range(7)if i!=3]
N=8
def rat(x):
    if isinstance(x,list):return arb(fmpq(int(x[0]),int(x[1])))
    x=Fraction(x)
    return arb(fmpq(x.numerator,x.denominator))
G4=list(map(rat,('5/126','-10/21','5/3','-20/9','1')))
G5=list(map(rat,('-1/77','5/22','-40/33','30/11','-30/11','1')))
G6=list(map(rat,('7/1716','-14/143','105/143','-350/143','105/26','-42/13','1')))
def dot(x,y):return sum(a*b for a,b in zip(x,y,strict=True))
def mul(A,B):
    C=[0]*(len(A)+len(B)-1)
    for i,a in enumerate(A):
        for j,b in enumerate(B):C[i+j]+=a*b
    return C
def pl(xs):
    f=[O]
    for t in xs:f=mul(f,[-t,1])
    return f
def at(f,y):
    z=0
    for c in f[::-1]:z=z*y+c
    return z
def prim(f):return [0]+[a/(j+1)for j,a in enumerate(f)]
def prod(xs):
    a=1
    for t in xs:a=a*t
    return a
def I(y,r,k):return y**(k+3)/(k+3)-r*y**(k+2)/(k+2)
def q(y,p,r):return y*(y-r)*(y*y-(4*p+3*r)*y/5+2*p*r/5)
def IQ(y,p,r):return y*y*(y-p)*(y-r)*(y-r)/5
class D:
    def __init__(self,v,d=None):
        self.v=v
        self.d=tuple(d)if d is not None else (Z,)*N
    def __add__(self,k):
        if not isinstance(k,D):return D(self.v+k,self.d)
        return D(self.v+k.v,(a+b for a,b in zip(self.d,k.d)))
    __radd__=__add__
    def __neg__(self):return D(-self.v,(-a for a in self.d))
    def __sub__(self,k):return self+-k
    def __rsub__(self,k):return k+-self
    def __mul__(self,k):
        if not isinstance(k,D):return D(self.v*k,(a*k for a in self.d))
        return D(self.v*k.v,(a*k.v+self.v*b for a,b in zip(self.d,k.d)))
    __rmul__=__mul__
    def __truediv__(self,k):
        if not isinstance(k,D):
            assert k!=0 and (not isinstance(k,arb)or not k.contains(0))
            return D(self.v/k,(a/k for a in self.d))
        assert not k.v.contains(0)
        m=self.v/k.v
        return D(m,((a-m*b)/k.v for a,b in zip(self.d,k.d)))
    def __rtruediv__(self,k):return D(k)/self
    def __pow__(self,i):
        assert isinstance(i,int)and i>=0
        if i==0:return D(O)
        return D(self.v**i,(i*self.v**(i-1)*a for a in self.d))
def val(z):return z.v if isinstance(z,D)else z
def nz(z):return not arb(val(z)).contains(0)
def ax(i,n):return [arb(j==i)for j in range(n)]
def solve(A,B):
    """Outward or exact Gaussian solve, choosing only interval nonzero pivots."""
    n=len(A)
    assert n and all(len(row)==n for row in A)and len(B)==n
    X=[list(a)+[b]for a,b in zip(A,B)]
    for j in range(n):
        k=max(range(j,n),key=lambda i:float(abs(arb(val(X[i][j])).mid())))
        X[j],X[k]=X[k],X[j]
        x=X[j][j]
        assert nz(x),(j,val(x))
        X[j]=[z/x if isinstance(z,(arb,D))else arb(z)/x for z in X[j]]
        for i in range(n):
            if i!=j:
                a=X[i][j]
                X[i]=[z-a*b for z,b in zip(X[i],X[j])]
    return [v[-1]for v in X]
def cardinal(xs):
    ws=[]
    for i,t in enumerate(xs):
        oth=xs[:i]+xs[i+1:]
        ds=prod(t-y for y in oth)
        assert nz(ds)
        ws.append(sum(a/(j+1) for j,a in enumerate(pl(oth)))/ds)
    return ws
def data(J):
    b,c=J[:2]; zz=list(J[2:]); zz.insert(3,P)
    aa=P+(-b*at(G5,P)+c*at(G4,P))/at(G6,P)
    nodal=[(x-aa)*at(G6,x)-b*at(G5,x)+c*at(G4,x)for x in J[2:]]
    ys=[zz[k]for k in ORDER]
    w0,*wx=cardinal([Z]+ys)
    p,s,t=ys[:3];r=ys[-1]
    assert p==P and nz(wx[0])
    H=[w*y*(1-y)*(2*y-1)for w,y in zip(wx,ys)]
    assert all(nz(h)for h in H[1:])
    qp=q(p,p,r); assert nz(qp)
    F=prim(pl([0,p,s,r]))
    # Generic polynomial integrals always use arb/D in well-defined denominators.
    E=sum(H[i]*prod(y-yy for yy in ys[3:])*at(F,y)for i,y in enumerate(ys[:3]))
    ne=[1/(H[i]*prod(y-z for j,z in enumerate(ys[1:],1)if j!=i))
        for i,y in enumerate(ys[1:],1)]
    dvec=[]
    for k in range(2):
        fp=p**(k+1)*(p-r); f0=-I(p,r,k)
        f1= IQ(s,p,r)/qp*fp-I(s,r,k)
        dvec.append([f0]+[(f1/ne[0])*a for a in ne])
    A=[[y**(k+1)*(y-r)for y in ys[:-1]]for k in range(4)]
    eta=[I(r,r,k)/r for k in range(2)]
    A.extend([[d+a*y for d,y in zip(dv[:-1],ys[:-1])]for dv,a in zip(dvec,eta)])
    weights=[H,[a*(2*y-1)**2 for a,y in zip(H,ys)]]
    C=[]
    for W in weights:
        T=[dot(W,[I(y,r,j)for y in ys])for j in range(4)]
        T.extend([a*dot(W,[y*y/2 for y in ys])for a in eta])
        C.append(solve(A,T)+[Z])
    G=C[1][-2]-(2*r-1)**2*C[0][-2]
    return nodal+[E,G],(aa,ys,w0,wx,H,qp,dvec,C,A,eta)
def dmap(J):
    x=[D(a,ax(i,N))for i,a in enumerate(J)]
    F,r=data(x)
    return [z.v for z in F], [list(z.d)for z in F]
def inverse(A):
    return list(map(list,zip(*[solve(A,ax(i,len(A)))for i in range(len(A))])))
def wire(x):
    m,e=x.mid().man_exp();m,e=int(m),int(e)
    return [str(m<<e), '1']if e>=0 else [str(m),str(1<<(-e))]
def ticket(path=None):
    return Path(path or Path(__file__).with_name("ticket.json"))
def make():
    x=list(map(rat,['.014334270155907181','.0041130854361713315',
       '.0605453291674547','.19593802235996569','.3680034118353808',
       '.6671144707567565','.8489711203499832','.9697357337354894']))
    for j in range(6):
        f,M=dmap(x)
        d=solve(M,f)
        x=[(a-b).mid()for a,b in zip(x,d)]
    f,M=dmap(x)
    B=inverse(M)
    tk={'center':list(map(wire,x)),
        'preconditioner':[list(map(wire,row))for row in B],
        'radius':['1',str(10**57)]}
    ticket().write_text(json.dumps(tk,indent=2)+'\n')
def check(path=None,verbose=True):
    T=json.loads(ticket(path).read_text())
    x=list(map(rat,T['center']))
    B=[list(map(rat,row))for row in T['preconditioner']]
    R=rat(T['radius'])
    assert len(x)==N and len(B)==N and all(len(t)==N for t in B)
    assert R>0
    K=[a+arb(0,R)for a in x]
    f,_=data(x)
    _,M=dmap(K)
    res=max((abs(dot(a,f))/R).upper() for a in B)
    con=max(sum(abs(arb(i==j)-dot(a,col))for j,col in enumerate(zip(*M))).upper()for i,a in enumerate(B))
    assert res<rat('2e-108') and con<rat('2e-46'),(res,con)
    E,V=data(K)
    aa,ys,w0,wx,H,qp,dvec,C,A,eta=V
    z=[ys[ORDER.index(i)]for i in range(7)]
    assert z[3]==P and z[0]>rat('3/50')and z[-1]<rat('97/100')
    assert all(v-u>rat('1/20')for u,v in zip(z,z[1:]))
    assert all(x>rat('2/125')for x in [w0]+wx)
    assert abs(dvec[0][0]*dvec[1][1]-dvec[0][1]*dvec[1][0])>rat('1/1000000')
    assert abs(C[0][-2])>rat('2/125')
    if verbose:
        print('8-dimensional fixed-point proof: scaled center residual < 2e-108 and box contraction norm < 2e-46.')
        print('literal midpoint first; six separated true roots, all 8 positive scalar masses > .016; rank-two first minor > 1e-6 and penultimate C_h0 > .016.')
    return K,V
if __name__=='__main__':
    import sys
    if len(sys.argv)>1 and sys.argv[1]=='make':make()
    check()
