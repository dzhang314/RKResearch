"""Outward original eight-equation contraction; no numerical optimizer."""
from pathlib import Path
from itertools import combinations
from fractions import Fraction as F
from flint import arb,fmpq,fmpq_mat,ctx
from moving import eq,val,add,scale

ctx.prec=1500
N=8
Z,O=arb(0),arb(1)
def rat(s):
    r=F(s)
    return fmpq(r.numerator,r.denominator)
def ar(s):return arb(rat(s))
class J:
    def __init__(self,x,d=None):
        self.x=arb(x)
        self.d=tuple(d)if d is not None else (Z,)*N
    @staticmethod
    def get(t):return t if isinstance(t,J)else J(t)
    def __add__(self,t):
        t=self.get(t)
        return J(self.x+t.x,(a+b for a,b in zip(self.d,t.d,strict=True)))
    __radd__=__add__
    def __neg__(self):return J(-self.x,(-v for v in self.d))
    def __sub__(self,t):return self+-self.get(t)
    def __rsub__(self,t):return self.get(t)+-self
    def __mul__(self,t):
        t=self.get(t)
        return J(self.x*t.x,(self.x*b+t.x*a for a,b in zip(self.d,t.d,strict=True)))
    __rmul__=__mul__
    def __truediv__(self,t):
        t=self.get(t)
        assert 0 not in t.x
        q=self.x/t.x
        return J(q,((a-q*b)/t.x for a,b in zip(self.d,t.d,strict=True)))
    def __rtruediv__(self,t):return self.get(t)/self
    def __pow__(self,k):
        if not k:return J(O)
        assert k>0 and isinstance(k,int)
        return J(self.x**k,(k*self.x**(k-1)*v for v in self.d))
    def sqrt(self):
        assert self.x>0
        q=self.x.sqrt()
        return J(q,(v/(2*q)for v in self.d))
def lift(c):
    return [J(x,(arb(int(i==j))for j in range(N)))for i,x in enumerate(c)]

def original_front_guards(U):
    import json,os
    from hashlib import sha256
    from moving import mul,nodal
    R=Path(os.environ.get("RK_RESEARCH_DIR",Path(__file__).resolve().parent.parent))
    src=(R/"erk11-fourteen-joint-positive-shifts"/"opening.json").read_bytes()
    assert sha256(src).hexdigest()=="cecfcb9f06d3b9d59cee5b6a57a41e3116fdf649b01489feb5ffd148a3b533f8"
    t=U["theta"];s=U["s"]
    pp=json.loads(src)["pivots"]
    G=[]
    for v in pp:
        a,b=[val([ar(u)for u in p],t)for p in v]
        assert 0 not in b
        G.append(a/b)
    a=(12*t*t-45*t+40)/(15*(t-2)**2);b=2/t;v=t*a;mh=v**3*(3*v*v-15*v+20)/16
    Q=nodal([Z,Z,O,O])
    L=[]
    for j in range(3):
        gg=[(i+1)*u for i,u in enumerate(([Z]*j+Q)[1:])]
        L.append(val(gg,a)-mh*val(gg,b))
    d=s*L[0]-L[1]
    assert 0 not in d
    ast=(s*L[1]-L[2])/d
    G += [d,ast-s,t,t-2,v,v-2]
    return G
def read(emit=False):
    import json
    c=list(map(rat,json.loads(Path(__file__).with_name("cross_root.json").read_bytes())))
    radius=rat("1e-100")
    C=[arb(p)for p in c];U=[arb(p,radius)for p in c]
    def g(p):return eq(p[:-1],J(O),p[-1],replaced=True)
    A=g(lift(C));D=g(lift(U))
    V=fmpq_mat([[v.mid().fmpq()for v in t.d]for t in A]).inv()
    assert V.det()!=0
    move=max(abs(sum(arb(V[i,j])*A[j].x for j in range(N))).upper()for i in range(N))
    con=max(sum(abs(arb(int(i==k))-sum(arb(V[i,j])*D[j].d[k]for j in range(N))).upper()
                for k in range(N))for i in range(N))
    assert move<ar("1e-154") and con<ar("1e-67") and move<arb(radius)*(1-con)
    f,G=eq(U[:-1],O,U[-1],True,True)
    assert all(0 in x for x in f)
    nodes=G["old"]+[G["a"],G["b"],O]
    assert all(0<v<1 for v in nodes[1:-1])
    gap=min(abs(a-b).lower()for a,b in combinations(nodes,2))
    assert gap>ar(".009")
    good=G["guards"]+G["lam"]+G["raw_taps"]+original_front_guards(G)+[U[-1]]
    assert min(abs(v).lower()for v in good)>ar("1e-12")
    assert G["raw_taps"][0]<0<G["raw_taps"][1]
    assert all(0 in x for x in G["scalar"])
    assert G["next"][0]>ar("2.9e-8") and G["next"][0]<ar("3e-8")
    if emit:
        print("eight original exact gates; radius 1e-100, outward move < 1e-154, Lipschitz < 1e-67")
        print("all 12 labels interior except 0,1 and separated > .009; all original guarded pivots > 1e-12")
        print("actual h,b, tau,signed outgoing a/b taps at w",*[v.str(20)for v in
              [G["h"],G["b"],U[-1],*G["raw_taps"][:2]]])
        print("first unpaid actual C4 and two distinct higher unary-affine tests",*[v.str(20)for v in G["next"]])
    return U,G

if __name__=="__main__":read(True)
