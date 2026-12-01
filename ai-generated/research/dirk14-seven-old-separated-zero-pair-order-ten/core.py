"""Exact degree-two scalar and raw primal tests with a genuine separated zero pool."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"dirk14-seven-old-late-origin-order-eleven"))
from geometry import Geo,Overlap,o
import sympy as S
from sympy.polys.rings import ring
from scalar import fixture


class Small(Geo):
    def __init__(self,rs):
        assert tuple(rs)==("5/9","3/11","1/3")
        delta,Uloc=fixture()
        self.Uloc=Uloc
        self.delta=delta
        self.radical=S.sqrt(S.Rational(str(delta)))
        self.K=K=S.QQ.algebraic_field(self.radical)
        self.Kdeg=K.mod.degree()
        self.rd=[K.unit**j for j in range(self.Kdeg)]
        self.ordcoeff={}
        self.Sig=[]
        self.rt=self.rd
        self.R,self.X=ring("X",K)
        self.Z,self.O=K.zero,K.one
        Z,O,X=self.Z,self.O,self.X
        self.B=X*(X-1)
        self.pairs=[[(O-r)/2,(O+r)/2]for r in [*[K.from_sympy(S.Rational(s))for s in rs],K.unit]]
        self.proper=self.pairs[0]+[O/2]+sum(self.pairs[1:],[])
        self.sites=[Z,O]+self.proper
        self.w0=[self.J(self.pro([X-y for j,y in enumerate(self.sites) if j!=i])/
               self.pro([x-y for j,y in enumerate(self.sites) if j!=i]),O)for i,x in enumerate(self.sites)]
        self.wc=dict(zip(self.sites,self.w0))
        assert all(self.w0)
        for j in range(14):assert self.dot(self.w0,[x**j if j else O for x in self.sites])==O/(j+1)
        self.Sig=[self.B*(X**i-self.q(6,(i+2)*(i+3)))for i in range(1,4)]
        self.cE=(O-self.u(Uloc))/2
        assert self.cE not in self.sites and self.cE not in (self.q(1,5),self.q(2,5))
        print("Exact scalar squared radial root, repeated U clock",delta,Uloc,flush=True)


class Sep(Overlap):
    def __init__(self,G):
        self.G=G
        Z,O,q,ev,J,dot=G.Z,G.O,G.q,G.ev,G.J,G.dot
        self.basis=[G.B*G.X**j for j in range(6)]
        self.cl=cl=[q(1,5),q(2,5),G.cE,*G.proper,G.cE]
        self.xx=[O-x for x in cl]
        self.w=[Z,Z,O,*[G.wc[x]for x in G.proper],-O]
        self.bold=[G.w0[0],Z,Z,Z,Z,Z,G.w0[1]]
        self.Sv=[[ev(p,x)for x in cl]for p in G.Sig]
        Q=[[ev(p,x)for x in cl[:3]]for p in G.Sig]
        assert o.rank(Q)==3
        N0=[[Z],[Z,Z]]
        for i,x in enumerate(cl[2:],2):
            s=O-x if i>=3 else Z
            r=o.solve(Q,[J(p,x)-s*ev(p,x)for p in G.Sig])
            N0.append(r if i==2 else r+[Z]*(i-3)+[s])
        self.N0=N0
        assert not any(self.defect(N0,0))
        self.bm=[o.solve(Q,[-s[j]for s in self.Sv])+[O if j==i else Z for i in range(3,13)]
                 for j in range(3,13)]
        self.ix=[(i,j)for j in range(3,13)for i in range(j+1,13)]
        self.coord=[[O if j==i else Z for j in range(13)]for i in range(13)]
        evb=[[ev(p,x)for x in cl]for p in self.basis]
        self.P=[evb[:5]+self.coord[:2],evb+self.coord[:2]]
        self.rep=[self.com(T)for T in self.P]
        d=self.d=[Z]*13
        ex=self.xx[2]
        d[2]=ex**2/2
        d[-1]=-d[2]
        self.hlin=[self.duald(z,d)for z in self.coord]

    def run(self):
        G=self.G;E=[];r=[];ans=[]
        expect=[4,8,12,16,20,24,29,32,33,34]
        def emit(label,e,m):
            E.extend(e);r.extend(m)
            p=G.affine(E,r,False)
            print(label,p[:2],flush=True)
            assert p[:2]==(expect[len(ans)],)*2 and p[2] is not None
            ans.append(self.add(self.N0,p[2]))
            return True
        for k in range(1,7):
            Dk=self.defect(self.N0,k)
            if not emit('retained D'+str(k),[self.dual(z,k)for z in self.rep[0]],
                        [-G.dot(z,Dk)for z in self.rep[0]]):return None
        dn=self.defect(self.N0,1)
        if not emit('original localized D1',[self.dual(z,1)for z in self.coord],
                    [a-b for a,b in zip(self.d,dn)]):return None
        H0=self.atr(self.N0,self.d)
        if not emit('genuine h on Z7',[self.duald(z,self.d)for z in self.rep[0]],
                    [-G.dot(H0,z)for z in self.rep[0]]):return None
        first=ans[-1]
        mid=False
        if emit('genuine h on shallow Z8',[self.duald(z,self.d)for z in self.rep[1]],
                    [-G.dot(H0,z)for z in self.rep[1]]):
            D2=self.defect(self.N0,2)
            mid=emit('raw D2 on shallow Z8',[self.dual(z,2)for z in self.rep[1]],
                    [-G.dot(D2,z)for z in self.rep[1]])
        if mid:
            m=G.affine(E,r)
            h0=self.atr(ans[-1],self.d)
            rankH=o.rank([[G.dot(r,v)for r in self.hlin]for v in m[3]])
            assert rankH==3 and len(m[3])==11
            self.extra=(E[:],r[:])
            print("True h image dimension after shallow conditions",rankH,"remaining kernel",len(m[3]),flush=True)
        return first

def run():
    G=Small(["5/9","3/11","1/3"])
    T=Sep(G)
    N=T.run()
    return T,N

if __name__=="__main__":run()
