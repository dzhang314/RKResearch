"""Outward rigorous joint nine-dimensional contraction; not an optimizer."""
from pathlib import Path
from itertools import combinations
from fractions import Fraction as F
from flint import arb,fmpq,fmpq_mat,ctx
from scalar import eq,val,add,scale

ctx.prec=1500
N=7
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
    from scalar import mul,nodal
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
    c=list(map(rat,json.loads(Path(__file__).with_name("root.json").read_bytes())))
    radius=rat("1e-140")
    C=[arb(p)for p in c];R=[arb(p,radius)for p in c]
    A=eq(lift(C),J(O));D=eq(lift(R),J(O))
    M=fmpq_mat([[u.mid().fmpq()for u in q.d]for q in A]);Q=M.inv()
    assert Q.det()!=0
    move=max(abs(sum(arb(Q[i,j])*A[j].x for j in range(N))).upper()for i in range(N))
    con=max(sum(abs(arb(int(i==k))-sum(arb(Q[i,j])*D[j].d[k]for j in range(N))).upper()
                for k in range(N))for i in range(N))
    assert move<ar("1e-220") and con<ar("1e-99") and move<arb(radius)*(1-con)
    F,U=eq(R,O,True)
    assert all(0 in x for x in F+U["truth"])
    clocks=[Z]+U["rr"]+[U[k]for k in ("h","e","z","w","a")]+[O]
    gap=min(abs(a-b).lower()for a,b in combinations(clocks,2))
    assert gap>ar(".043")
    assert min(abs(d).lower()for d in U["guards"])>ar("4.3e-9")
    ff=original_front_guards(U)
    assert all(0 not in d for d in ff)
    assert abs(U["guards"][-1]).lower()>ar("4.77e-4")
    assert abs(U["cross"]).lower()>ar("4.04e-7") and U["cross"]<0
    if emit:
        print("seven exact equations including original C2 recurrence and J5(w)=0; radius 1e-140")
        print("outward center move < 1e-220 and contraction < 1e-99; all original F8/F9 source divisors live")
        print("rho,u/rho,x/rho,y/rho,a,Theta,w",*[v.str(19)for v in R])
        print("old rough h,e,z",*[U[k].str(19)for k in ("h","e","z")])
        print("original x/y evaluator determinant",U["guards"][-1].str(22),"; all eleven labels separated by > .043")
        print("next genuine common z-actuator cross (unpaid)",U["cross"].str(22))
    return R,U
if __name__=="__main__":read(True)
