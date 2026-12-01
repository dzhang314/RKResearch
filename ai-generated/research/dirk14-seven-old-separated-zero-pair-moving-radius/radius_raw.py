"""Pay the true h and D2 actions with a genuinely changed scalar radius."""
import sys
from pathlib import Path
D=Path(__file__).resolve().parent.parent
for d in ['dirk14-seven-old-separated-zero-pair-order-eleven',
          'dirk14-seven-old-separated-zero-pair-order-ten']:
    sys.path.insert(0,str(D/d))
from core import Geo,Small,Sep,o,S
from flint import fmpq as Q
from sympy.polys.rings import ring
import pencil
from axes import scaled
from moving_scalar import geometry,eval_radius

class NewSmall(Geo):
    def __init__(self,r):
        delta,u=eval_radius(r)
        self.Uloc=Q(str(u));self.delta=Q(str(delta))
        self.radical=S.sqrt(delta)
        self.K=K=S.QQ.algebraic_field(self.radical)
        self.Kdeg=K.mod.degree()
        assert self.Kdeg==2
        self.rd=[K.unit**j for j in range(self.Kdeg)]
        self.ordcoeff={}
        self.rt=self.rd
        self.R,self.X=ring("X",K)
        self.Z,self.O=K.zero,K.one
        Z,O,X=self.Z,self.O,self.X
        self.B=X*(X-1)
        self.pairs=[[(O-z)/2,(O+z)/2]for z in [K.from_sympy(S.Rational(t))for t in [r,"3/11","1/3"]]+[K.unit]]
        self.proper=self.pairs[0]+[O/2]+sum(self.pairs[1:],[])
        self.sites=[Z,O]+self.proper
        assert len(set(self.sites))==11
        self.w0=[self.J(self.pro([X-y for j,y in enumerate(self.sites) if j!=i])/
               self.pro([x-y for j,y in enumerate(self.sites) if j!=i]),O)for i,x in enumerate(self.sites)]
        self.wc=dict(zip(self.sites,self.w0))
        assert all(self.w0)
        for j in range(14):
            assert self.dot(self.w0,[x**j if j else O for x in self.sites])==O/(j+1)
        self.Sig=[self.B*(X**i-self.q(6,(i+2)*(i+3)))for i in range(1,4)]
        self.cE=(O-self.u(u))/2
        assert self.cE not in self.sites and self.cE not in (self.q(1,5),self.q(2,5))
        print("Exact genuinely moved first radius / last-radius square / pair U",r,delta,u,flush=True)


def state(T):
    n=T.run()
    assert n is not None
    G=T.G;Z=G.Z
    E,R=T.extra
    dlin=[T.dual(z,2)for z in T.coord]
    x,y=T.xx[-1],T.xx[-2]
    ll=2*(3*x-y)*(x-y)/(3*x*x)
    eta=x*(G.q(4,3)-ll)
    dn,h0=T.defect(T.N0,2),T.atr(T.N0,T.d)
    E=E+[[d-ll*h for d,h in zip(v1,v2)]for v1,v2 in zip(dlin,T.hlin)]
    R=R+[ll*a+eta*b-c for a,b,c in zip(h0,T.d,dn)]
    aa=G.affine(E,R)
    assert aa[:2]==(37,37)
    hImage=[[G.dot(v,d)for v in T.hlin]for d in aa[3]]
    inds=[];vs=[]
    for i,v in enumerate(hImage):
        if o.rank(vs+[v])>len(vs):vs.append(v);inds.append(i)
    assert len(inds)==2
    sel=[];mat=[]
    for i in range(11,1,-1):
        v=[u[i]/T.w[i]for u in vs]
        if o.rank(mat+[v])>len(mat):mat.append(v);sel.append(i)
    assert len(sel)==2
    p=[aa[3][j]for j in inds]
    dirs=[]
    for j in range(2):
        cc=o.solve(mat,[G.O if i==j else G.Z for i in range(2)])
        dirs.append([cc[0]*u+cc[1]*v for u,v in zip(*p)])
    h0=T.atr(T.add(T.N0,aa[2]),T.d)
    cent=scaled(scaled(aa[2],dirs[0],-h0[sel[0]]/T.w[sel[0]]),dirs[1],-h0[sel[1]]/T.w[sel[1]])
    N0=T.add(T.N0,cent)
    H0=T.atr(N0,T.d)
    nn=[];hn=[]
    for u in dirs:
        v=T.add(T.N0,u)
        v=[[a-b for a,b in zip(x,y)]for x,y in zip(v,T.N0)]
        nn.append(v);hn.append(T.atr(v,T.d))
    assert all(H0[j]==Z for j in sel)
    pp=G.affine(E+T.hlin,[Z]*(len(R)+13))
    assert pp[:2]==(39,39) and len(pp[3])==6
    return T,E,R,N0,H0,dirs,nn,hn,pp[3],[ll,eta]


def build(rad):
    T=Sep(NewSmall(rad))
    d=state(T)
    G=T.G
    bd,csis,c,ev=pencil.calc(d)
    mat=[[w.get(k,G.Z)for k in [(1,0),(0,1)]]for w in c]
    assert o.rank(mat)==2
    x,y=o.solve(mat,[-w.get((0,0),G.Z)for w in c])
    assert ev(bd,x,y) and not any(ev(p,x,y)for p in csis)
    return pencil.specialize(d,x,y)

if __name__=="__main__":
    geometry()
    for r in ("111/200","9/16"):
        build(r)
