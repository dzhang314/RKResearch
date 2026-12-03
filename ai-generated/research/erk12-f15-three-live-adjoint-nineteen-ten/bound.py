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

def read(emit=False):
    import json
    q=json.loads(Path(__file__).with_name("arm_root.json").read_bytes())
    c=list(map(rat,q["center"]));piv=q["pivots"];sgn=q["branch"]
    assert piv==[0,9,8,2] and sgn==-1
    radius=rat("1e-99")
    C=[arb(u)for u in c];X=[arb(u,radius)if j in piv else arb(u)for j,u in enumerate(c)]
    def aux(v):
        u=list(map(J,v))
        for k,j in enumerate(piv):
            u[j]=J(v[j],(arb(int(i==k))for i in range(N)))
        A,G=ingress(u,J(O),sgn,True)
        return A+[G["firsthigh"]]
    A=aux(C);D=aux(X)
    M=fmpq_mat([[r.mid().fmpq()for r in v.d]for v in A]).inv()
    assert M.det()!=0
    move=max(abs(sum(arb(M[i,j])*A[j].x for j in range(N))).upper()for i in range(N))
    L=max(sum(abs(arb(int(i==k))-sum(arb(M[i,j])*D[j].d[k]for j in range(N))).upper()
                for k in range(N))for i in range(N))
    assert move<ar("1e-135") and L<ar("1e-56") and move<arb(radius)*(1-L),(move.str(15),L.str(15))
    F,G=ingress(X,O,sgn,True)
    assert all(0 in u for u in F+[G["firsthigh"],G["etaNv"]])
    assert 0 not in G["secondhigh"] and 0 not in G["d3test"]
    G["theta"]=X[10];G["s"]=X[1]/X[0]
    alpha=2*(1-X[9])/3-G["beta"]*X[9]
    gd=G["guards"]+[G["xyd"],G["Ecw"],alpha]+original_front_guards(G)
    assert min(abs(u).lower()for u in gd)>ar("1e-10")
    nodes=G["old"]+G["raw"][:2]+[O]
    assert min(abs(a-b).lower()for a,b in combinations(nodes,2))>ar(".026")
    if emit:
        print("four original equations at a true real root; radius 1e-99, move <1e-135, Lipschitz <1e-56")
        print("all twelve labels distinct, separation >.026; physical/alpha/beta/weight pivots >1e-10")
        print("actual alpha,beta and visibly nonzero response up through all three earlier sources",
              alpha.str(18),G["beta"].str(18),*[v.str(18)for v in G["v"]])
        print("remaining actual second high and d3",G["secondhigh"].str(18),G["d3test"].str(18))
    return X,G

if __name__=="__main__":read(True)
