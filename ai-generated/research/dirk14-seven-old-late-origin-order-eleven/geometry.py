"""Two distinct zero helpers and an independent live late origin."""
from fractions import Fraction
from functools import reduce
from operator import mul
from flint import fmpq, fmpq_mat, fmpq_poly
import sympy as S
from sympy.polys.rings import ring
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = spec_from_file_location(
    "old", HERE.parent/"dirk14-seven-old-two-proper-repeats-p4/replay.py")
o = module_from_spec(spec)
spec.loader.exec_module(o)


def scalar(anchors,squared=False):
    Y=fmpq_poly([0,1])
    mom=lambda p:sum((a/(2*i+1)for i,a in enumerate(p.coeffs())),fmpq(0))
    p=Y-1
    for a in anchors:p*=Y-(a if squared else a*a)
    den=mom(p)
    assert den
    delta=mom(Y*p)/den
    assert 0<delta<1 and delta not in [a if squared else a*a for a in anchors]
    assert not mom(p*(Y-delta))
    return delta


class Geo:
    def __init__(self,anchors=None,squared=False):
        self.anchors=tuple(map(fmpq,anchors or ('1/10','3/10','1/2','7/10')))
        self.delta=delta=scalar(self.anchors,squared)
        sq=[x if squared else x*x for x in self.anchors]+[delta]
        roots=[S.sqrt(S.Rational(str(x))) for x in sq]
        self.radicals=[t for t in roots if not t.is_Rational]
        self.K=K=S.QQ.algebraic_field(*self.radicals)
        self.R,self.X=ring("X",K)
        self.Z,self.O=K.zero,K.one
        self.B=self.X*(self.X-1)
        self.Kdeg=K.mod.degree()
        self.rt=[K.unit**j for j in range(self.Kdeg)]
        rs=[K.from_sympy(x)for x in roots]
        self.proper=[(self.O+s*r)/2 for r in rs for s in (-1,1)]
        self.nodes=[self.Z,self.O]+self.proper
        assert len(set(self.nodes))==12
        assert all(x != self.q(1,2) and not (x*(1-x)==self.q(1,10))for x in self.proper)
        self.cards=[self.pro([self.X-y for j,y in enumerate(self.nodes)if i!=j])/
                     self.pro([x-y for j,y in enumerate(self.nodes)if i!=j])
                    for i,x in enumerate(self.nodes)]
        self.weights=[self.J(p,self.O)for p in self.cards]
        assert all(self.weights)
        assert all(self.dot(self.weights,[x**k if k else self.O for x in self.nodes])==self.O/(k+1)
                   for k in range(14))
        self.Sig=[self.B*(self.X**i-self.q(6,(i+2)*(i+3)))for i in range(1,4)]
        assert all(not self.J(P,self.O) for P in self.Sig)
        self.ordcoeff={}
    def q(self,m,n=1):return self.K.from_sympy(S.Rational(m,n))
    def u(self,x):return self.K.from_sympy(S.Rational(str(x)))
    def pro(self,terms):return reduce(mul,terms,self.O)
    def dot(self,a,b):return sum((u*v for u,v in zip(a,b)),self.Z)
    def ev(self,p,x):return sum((u*(x**i if i else self.O)for (i,),u in p.items()),self.Z)
    def J(self,p,x):return sum((u*x**(i+1)/(i+1) for (i,),u in p.items()),self.Z)
    def coords(self,x):
        s=list(x.to_list())[::-1]
        return [fmpq(str(s[i]))if i<len(s) else fmpq(0)for i in range(self.Kdeg)]
    def once(self,u):
        try:return self.ordcoeff[u]
        except KeyError:
            w=tuple(self.coords(u*v)for v in self.rt)
            self.ordcoeff[u]=w
            return w
    def reconstruct(self,rr):
        return [sum((self.u(a)*p for a,p in zip(rr[i:i+self.Kdeg],self.rt)),self.Z)
                for i in range(0,len(rr),self.Kdeg)]
    def affine(self,E,b,K=True):
        d=self.Kdeg
        n=len(E[0])*d
        mat=[]
        for eq,u in zip(E,b):
            tt=[self.once(a)for a in eq]
            bb=self.coords(u)
            for j in range(d):
                mat.append([k[j]for t in tt for k in t]+[bb[j]])
        mat=fmpq_mat(mat)
        rr,fr=mat.rref()
        piv=[]
        v=[fmpq(0)]*n
        for i in range(fr):
            j=next((j for j in range(n)if rr[i,j]),n)
            if j==n:return Fraction(fr-1,d),Fraction(fr,d),None,[]
            v[j]=rr[i,n]
            piv.append(j)
        assert fr%d==0
        kernel=[]
        if K:
            assert all(sum(j+k in piv for k in range(d)) in (0,d)for j in range(0,n,d))
            pivs=set(piv)
            for j in (j for j in range(0,n,d)if j not in pivs):
                q=[fmpq(0)]*n
                q[j]=fmpq(1)
                for i,k in enumerate(piv):q[k]=-rr[i,j]
                kernel.append(self.reconstruct(q))
        return fr//d,fr//d,self.reconstruct(v),kernel


class Overlap:
    def __init__(self,G,order=None,gamma=None,helper=None):
        self.G=G
        Z,O,q,ev,J,dot=G.Z,G.O,G.q,G.ev,G.J,G.dot
        self.basis=[G.B*G.X**j for j in range(6)]
        self.order=order= order or list(range(10))
        gamma= gamma if gamma is not None else q(1,2)
        helper=helper or [q(1,5),q(2,5)]
        self.cl=cl=[*helper,*[G.proper[j]for j in order],Z]
        self.xx=[O-x for x in cl]
        self.w=w=[Z,Z,*[G.weights[2+j]for j in order],(O-gamma)*G.weights[0]]
        self.bold=[gamma*G.weights[0],Z,Z,Z,Z,Z,G.weights[1]]
        assert len(set(cl))==13
        assert all(self.w[2:]) and self.bold[0] and self.bold[6]
        self.Sv=[[ev(p,x)for x in cl]for p in G.Sig]
        Q=[[ev(p,x)for x in cl[:3]]for p in G.Sig]
        assert o.rank(Q)==3 and o.rank([[J(p,x)for p in G.Sig]for x in cl[:2]])==2
        l=[[Z],[Z,Z]]
        for i,x in enumerate(cl[2:],2):
            s=O-x if i>=3 else Z
            r=o.solve(Q,[J(p,x)-s*ev(p,x)for p in G.Sig])
            l.append(r if i==2 else r+[Z]*(i-3)+[s])
        self.N0=l
        assert self.defect(l,0)==[Z]*13

        bm=[]
        for j in range(3,13):
            r=o.solve(Q,[-v[j]for v in self.Sv])
            bm.append(r+[O if j==i else Z for i in range(3,13)])
        self.bm=bm
        self.ix=[(i,j)for j in range(3,13)for i in range(j+1,13)]
        evb=[[ev(p,x)for x in cl]for p in self.basis]
        self.coord=[[O if j==i else Z for j in range(13)]for i in range(13)]
        self.P=[evb[:5]+self.coord[:2],evb+self.coord[:2]]
        self.rep=[self.com(Sv)for Sv in self.P]
        assert list(map(len,self.rep))==[4,5]
        y=self.xx[-2]
        assert y and y!=O
        self.lam=2*(3-y)*(1-y)/3
        self.eta=q(4,3)-self.lam
        d=[Z]*12+[self.w[-1]/2]
        self.d=d
        self.hlin=[self.duald(z,d)for z in self.coord]
        self.shape=[]
        self.core()

    def com(self,ys):
        rr=self.Sv[:]
        z=[]
        for a in ys:
            if o.rank(rr+[a])>len(rr):
                rr.append(a)
                z.append(a)
        return z
    def defect(self,N,j):
        G=self.G; w=self.w; X=self.xx
        return [sum((w[i]*(X[i]**j if j else G.O)*N[i][k]for i in range(k,13)),G.Z)
                -w[k]*X[k]**(j+1)/(j+1)for k in range(13)]

    def atr(self,N,d):
        return [sum((d[i]*N[i][j]for i in range(j,13)),self.G.Z)for j in range(13)]
    def dual(self,z,k):
        dot=self.G.dot
        return [(self.xx[i]**k-self.xx[j]**k)*dot(self.bm[j-3],z)for i,j in self.ix]
    def duald(self,z,d):
        dot=self.G.dot
        return [(d[i]/self.w[i]-d[j]/self.w[j])*dot(self.bm[j-3],z)for i,j in self.ix]
    def act(self,N,z):return [self.G.dot(r,z)for r in N]
    def add(self,N,params):
        Z=self.G.Z
        N=[q+[Z]*(13-len(q))for q in N]
        for (i,j),u in zip(self.ix,params):
            if u:
                for k,s in enumerate(self.bm[j-3]):
                    N[i][k]+=u*s/self.w[i]
                    N[j][k]-=u*s/self.w[j]
        return [r[:j+1]for j,r in enumerate(N)]

    def core(self):
        d=self.d
        Z=self.G.Z;dot=self.G.dot
        E1=[];b1=[]
        N0=self.N0
        for k in range(1,7):
            D=self.defect(N0,k)
            E1.extend(self.dual(z,k)for z in self.rep[0])
            b1.extend(-dot(D,z)for z in self.rep[0])
        D1=self.defect(N0,1)
        E1.extend(self.dual(z,1)for z in self.coord)
        b1.extend(d[j]-D1[j]for j in range(13))
        D2=self.defect(N0,2)
        h0=self.atr(N0,d)
        E2=E1+[self.duald(z,d)for z in self.rep[1]]
        b2=b1+[-dot(h0,z)for z in self.rep[1]]
        ra=self.G.affine(E2,b2,False)
        self.coreA=ra[:2]
        if ra[2] is None:return
        la,eta=self.lam,self.eta
        E3=E2+[[a-la*b for a,b in zip(self.dual(z,2),w)]for z,w in zip(self.coord,self.hlin)]
        b3=b2+[la*h+eta*x-y for h,x,y in zip(h0,d,D2)]
        rb=self.G.affine(E3,b3)
        self.coreB=rb[:2]
        if rb[2] is None:return
        self.shape=[E3,b3,rb[2],rb[3]]
        self.N=self.add(N0,rb[2])
        self.h=self.atr(self.N,d)
        assert self.defect(self.N,1)==d
        assert self.defect(self.N,2)==[la*x+eta*y for x,y in zip(self.h,d)]
        assert not any(dot(self.h,z)for z in self.P[1])
        self.im=[[dot(v,x)for v in self.hlin]for x in rb[3]]

    def action_test(self):
        G=self.G
        E,b,val,ker=self.shape
        h=self.h
        A=E+self.hlin+[self.duald(z,h)for z in self.rep[0]]
        B=[G.Z]*(len(E)+13)+[-G.dot(h,self.act(self.N,z))for z in self.rep[0]]
        out=G.affine(A,B,False)
        return out[:2],self.add(self.N,out[2])if out[2] is not None else None


def balanced():
    squares = tuple(map(fmpq, ("1/9", "5/7", "1/100", "49/100")))
    a, b = squares[:2]
    assert a*b-(a+b)/5+fmpq(3,35)==0
    G = Geo(squares, True)
    assert G.delta==fmpq(478979,845000) and G.Kdeg==4
    z = G.B*G.pro(G.X-(1-x) for x in G.proper[:4])
    p = G.pro(G.X-(1-x) for x in G.proper[4:])
    jp = G.R.from_dict({(i+1,):u/(i+1) for (i,),u in p.items()})
    assert G.J(z,G.O)==G.J(jp*z,G.O)==G.Z
    assert G.J(p*z,G.O)==G.J(G.X*p*z,G.O)==G.Z
    T = Overlap(G)
    assert T.coreA==(33,33) and T.coreB==(37,37)
    assert len(T.im)==8 and o.rank(T.im)==2
    print("Exact radius squares:", *squares, G.delta, flush=True)
    print("Balanced scalar gates and undivided field ranks:", T.coreA, T.coreB, flush=True)
    return T
