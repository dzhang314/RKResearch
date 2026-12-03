"""Outward contraction for three true primitive equations, with a separate exact high interpolation."""
from pathlib import Path
from itertools import combinations
from fractions import Fraction as F
from flint import arb,fmpq,fmpq_mat,ctx
from contact import eq,val,add,scale

ctx.prec=1500
N=3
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
    from contact import mul,nodal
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
    q=json.loads(Path(__file__).with_name("contact_root.json").read_bytes())
    c=list(map(rat,q["center"]))
    piv=q["pivots"]
    assert piv==[0,4,2]
    radius=rat("1e-97")
    C=[arb(v)for v in c];U=[arb(v,radius)if i in piv else arb(v)for i,v in enumerate(c)]
    def aux(p):
        v=list(map(J,p))
        for j,i in enumerate(piv):v[i]=J(p[i],(arb(int(j==k))for k in range(N)))
        return eq(v,J(O))[:3]
    A=aux(C);D=aux(U)
    M=fmpq_mat([[v.mid().fmpq()for v in t.d]for t in A]).inv()
    assert M.det()!=0
    move=max(abs(sum(arb(M[i,j])*A[j].x for j in range(N))).upper()for i in range(N))
    con=max(sum(abs(arb(int(i==k))-sum(arb(M[i,j])*D[j].d[k]for j in range(N))).upper()
                for k in range(N))for i in range(N))
    assert move<ar("1e-141") and con<ar("1e-63") and move<arb(radius)*(1-con)
    E,G=eq(U,O,True)
    assert all(0 in x for x in E[:4])
    assert all(0 not in x for x in E[4:])
    assert 0 in G["loc10"]
    assert 0 in G["C2"] and 0 not in G["Jw"] and 0 not in G["wamp"]
    assert min(abs(v).lower()for v in G["guards"]+original_front_guards(G))>ar("1e-11")
    nodes=G["old"]+[G["raw"][1],O]
    assert all(0<v<1 for v in nodes[1:-1])
    assert min(abs(a-b).lower()for a,b in combinations(nodes,2))>ar(".006")
    a,b,w,_=G["raw"]
    assert 0 in a-G["old"][2] and 0 not in G["dp"]
    from contact import mul,nodal,I
    NN=mul(G["K9"],nodal([b,O]))
    assert 0 in I(NN,O,O) and 0 not in G["dz"] and 0 not in G["dh"]
    if emit:
        print("three original exact low gates; radius 1e-97, outward move < 1e-141, Lipschitz < 1e-63")
        print("eleven distinct scalar labels, separation >.006, literal a=u; all required physical pivots >1e-11")
        print("actual paired independence delta / rho K9",G["detpair"].str(18),G["Q"].str(18))
        print("actual extra nodal and safe-affine guards",G["dz"].str(18), G["dh"].str(18))
        print("actual old-head x/y pivot",G["guards"][3].str(18),"; z and release",G["z"].str(18),G["dp"].str(18))
    return U,G

if __name__=="__main__":read(True)
