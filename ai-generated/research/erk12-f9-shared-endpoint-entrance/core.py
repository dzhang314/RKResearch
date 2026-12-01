"""Exact actual mixed old-and-scalar rank frame, using the frozen R6 true word construction."""
import ast,os
import sympy as sy
from pathlib import Path
from hashlib import sha256
from itertools import product
RDIR=Path(os.getenv('RK_RESEARCH_DIR',str(Path(__file__).resolve().parent.parent)))
FILE=RDIR/'erk12-twenty-one-real'/'build21.py'
assert sha256(FILE.read_bytes()).hexdigest()=='2eb3699ea6712e2598054564db7e6994ea4d4c4b9d00030cb961be88a83e2b79'
S0=sy.sqrt(sy.Rational(75,209)-2*sy.sqrt(11559)/627)
T0=sy.sqrt(sy.Rational(75,209)+2*sy.sqrt(11559)/627)
K=sy.QQ.algebraic_field(S0,T0)
assert K.mod.degree()==8
Q=lambda n,d=1:K(sy.QQ(n,d))
Z,O=K.zero,K.one
S,T=map(K.from_sympy,[S0,T0])
ys=[Z,(1-T)/2,Q(1,4),(1-S)/2,(1+S)/2,Q(3,4),(1+T)/2,O]
a,b,p=ys[1],ys[2],ys[4]
assert 107**2<11559<108**2
assert 0<225-2*108<225-2*107<627/4
assert 627/4<225+2*107<225+2*108<627
def pad(a,n):return list(a)+[Z]*(n-len(a))
def add(a,b,t=O):
    n=max(len(a),len(b))
    return [u+t*v for u,v in zip(pad(a,n),pad(b,n),strict=True)]
def s(a,t):return [t*v for v in a]
def e(j,n):return [O if i==j else Z for i in range(n)]
def dt(a,b):return sum((x*y for x,y in zip(a,b)),Z)
def ev(a,x):
    q=Z
    for y in reversed(a):q=x*q+y
    return q
def mul(a,b):
    out=[Z]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):out[i+j]+=x*y
    return out
def I(a):return [Z]+[x/(i+1)for i,x in enumerate(a)]
def ell(a):return ev(I(a),O)
def nd(xs):
    h=[O]
    for x in xs:h=mul(h,[-x,O])
    return h
def powrow(x,n):return [x**i for i in range(n)]
def coords(A):return [sum(x,Z)for x in A]
def cardinal(xs):
    w=[]
    for i,x in enumerate(xs):
        f=nd(z for j,z in enumerate(xs)if i!=j)
        w.append(ell(f)/ev(f,x))
    return w
def solve(A,B):
    n=len(A)
    B=[list(a) if isinstance(a,(list,tuple)) else [a]for a in B]
    U=[list(row)+b for row,b in zip(A,B,strict=True)]
    for j in range(n):
        k=next(k for k in range(j,n)if U[k][j]!=Z)
        U[j],U[k]=U[k],U[j]
        U[j]=s(U[j],O/U[j][j])
        for k in range(n):
            if k!=j:U[k]=add(U[k],U[j],-U[k][j])
    return [u[n:]for u in U]
def sol(A,b):return [x[0]for x in solve(A,b)]
def Efun(D,x):return [ev(v,x)for v in zip(*D)]
def Ifun(D,x):return [ev(I(v),x)for v in zip(*D)]
tree=ast.parse(FILE.read_text())
fun=[d for d in tree.body if isinstance(d,ast.FunctionDef)and d.name=='reverse']
assert len(fun)==1
class ExactOne(ast.NodeTransformer):
    def visit_BinOp(self,node):
        node=self.generic_visit(node)
        if isinstance(node.op,ast.Div) and isinstance(node.left,ast.Constant) and node.left.value==1:
            node.left=ast.copy_location(ast.Name(id='O',ctx=ast.Load()),node.left)
        return node
code=ast.fix_missing_locations(ExactOne().visit(ast.Module(body=fun,type_ignores=[])))
exec(compile(code,str(FILE),'exec'))

def canonical():
    """The rough B=1 is a paid shared old observation, not an extra old signed pair."""
    Ln,Dn=reverse(a/p,b/p,O/p)
    L=[s(r,p)for r in Ln]
    D=[s(r,O/p**k)for k,r in enumerate(Dn)]
    assert coords(L)==[Z,a,b,p,p,O]
    assert all(ev(x,Z)==u for x,u in zip(zip(*D,strict=True),e(0,6),strict=True))
    assert Efun(D,p)==e(4,6)
    assert Ifun(D,p)==pad(L[4],6)
    # Polynomial coordinate of actual B; the nonzero raw contribution is hidden directly at primal zero.
    column=[row[5]for row in D]
    model=nd([Z,p,p/2])
    assert column[-1]!=Z and column==s(model,column[-1])
    dd=[dt(row,coords(L))-x*x/2 for row,x in zip(L,coords(L),strict=True)]
    assert dd[5]!=Z
    # All truthful degrees through three and an original grade-four deficiency on B.
    c=coords(L)
    W={():([O]*6,[O])}
    for j in range(1,5):
        for w in product('LY',repeat=j):
            u,v=W[w[1:]]
            W[w]=([dt(row,u)for row in L],I(v))if w[0]=='L' else ([x*y for x,y in zip(c,u,strict=True)],[Z]+v)
            xx,q=W[w]
            if j<=3:assert add(q,[dt(row,xx)for row in D],-O)==[Z]*4
            assert xx[4]==ev(q,p)
    H=cardinal(ys)
    Rad=K.from_sympy(sy.sqrt(11559))
    endweight=Q(331,14490)
    pair0=Q(240061,1708210)
    pair1=Q(216369,2632693252)
    quarter=Q(65536,334215)
    assert H==[endweight,pair0-pair1*Rad,quarter,pair0+pair1*Rad,
              pair0+pair1*Rad,quarter,pair0-pair1*Rad,endweight]
    assert 240061*2632693252>108*216369*1708210
    assert all(dt(H,[y**j for y in ys])==Q(1,j+1)for j in range(12))
    print('exact eight separated real scalar nodes, strictly positive scalar masses, and all degree-eleven moments; shared A,B actual cubic frame full')
    print('A truly pays through size-four old words; I_p D_R is its literal row; B is genuinely rough, with cubic column Y(Y-p)(Y-p/2) up to its actual nonzero scale')
    return L,D,W,H

if __name__=="__main__":
    canonical()
