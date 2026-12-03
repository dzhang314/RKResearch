"""Outward contraction for three true primitive equations, with a separate exact high interpolation."""
from pathlib import Path
from itertools import combinations
from fractions import Fraction as F
from flint import arb,fmpq,fmpq_mat,ctx
from arm import ingress,val,add,scale

ctx.prec=1500
N=4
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
    from arm import mul,nodal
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

from z_gate import evaluate

def read(emit=False):
    import json
    q=json.loads(Path(__file__).with_name("zroot4.json").read_bytes())
    c=list(map(rat,q["center"]))
    p=q["pivots"]; sign=q["branch"]
    assert p==[8,0,1,2] and sign==-1
    rad=rat("1e-100")
    C=[arb(x)for x in c];U=[arb(x,rad)if i in p else arb(x)for i,x in enumerate(c)]
    def fun(x):
        v=list(map(J,x))
        for i,j in enumerate(p):v[j]=J(x[j],(arb(int(i==k))for k in range(N)))
        return evaluate(v,J(O),sign)[:4]
    A=fun(C);B=fun(U)
    W=fmpq_mat([[x.mid().fmpq()for x in aa.d]for aa in A]).inv()
    assert W.det()!=0
    move=max(abs(sum(arb(W[i,j])*A[j].x for j in range(N))).upper()for i in range(N))
    con=max(sum(abs(arb(int(i==l))-sum(arb(W[i,j])*B[j].d[l]for j in range(N))).upper()
                for l in range(N))for i in range(N))
    assert move<ar("1e-135") and con<ar("1e-56") and move<arb(rad)*(1-con),(move.str(12),con.str(12))
    F,G=evaluate(U,O,sign,True);T=G["full"]
    assert all(0 in v for v in F[:4]) and all(0 not in v for v in F[4:])
    G["theta"]=T[10];G["s"]=T[1]/T[0]
    assert 0 not in G["z_slope"]
    gd=G["guards"]+original_front_guards(G)+[G["xyd"],G["Ecw"]]
    assert min(abs(v).lower()for v in gd)>ar("1e-9")
    ns=G["old"]+G["raw"][:2]+[O]
    assert min(abs(a-b).lower()for a,b in combinations(ns,2))>ar(".0177")
    if emit:
        print("four original ingress and first high equations at exact real root; radius 1e-100")
        print("guarded common-z affine slope",G["z_slope"].str(19),"; actual z",T[8].str(19),"; labels separated >.0177")
        print("original second no-tap and d3 gates still separate",*[v.str(20)for v in F[4:]])
    return T,G

if __name__=="__main__":read(True)
