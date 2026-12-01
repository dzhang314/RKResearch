"""Exact actual mixed old-and-scalar rank frame, using the frozen R6 true word construction."""
import ast,os
import sympy as sy
from pathlib import Path
from hashlib import sha256
from itertools import product
RDIR=Path(os.getenv('RK_RESEARCH_DIR',str(Path(__file__).resolve().parent.parent)))
FILE=RDIR/'erk12-twenty-one-real'/'build21.py'
assert sha256(FILE.read_bytes()).hexdigest()=='2eb3699ea6712e2598054564db7e6994ea4d4c4b9d00030cb961be88a83e2b79'
S0=sy.sqrt((15-2*sy.sqrt(15))/33)
T0=sy.sqrt((15+2*sy.sqrt(15))/33)
K=sy.QQ.algebraic_field(S0,T0)
assert K.mod.degree()==8
Q=lambda n,d=1:K(sy.QQ(n,d))
Z,O=K.zero,K.one
S,T=map(K.from_sympy,[S0,T0])
p=Q(1,2)
a=(1-T)/2
b=(1-S)/2
ys=[Z,a,b,p,1-b,1-a,O]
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
def source(alpha=Q(1,10),beta=-Q(1,7),verbose=True):
    L,D=reverse(a,b,p)
    cc=coords(L)
    assert cc==[Z,a,b,O,O,p]
    dd=[dt(row,cc)-y*y/2 for row,y in zip(L,cc,strict=True)]
    assert dd[-1]!=Z
    M=[powrow(y,4)+[v,y*v]for y,v in zip(cc,dd,strict=True)]
    Mi=solve(M,[e(i,6)for i in range(6)])
    assert Mi[:4]==D
    A=L[-1]
    B=add(add(s(Ifun(D,p),2),pad(A,6),-O),add(s(Mi[3],alpha),Mi[5],beta))
    B0=add(s(Ifun(D,p),2),pad(A,6),-O)
    assert sum(B,Z)==p
    assert B[-1]!=Z
    ddB=dt(B,cc)-p*p/2
    assert ddB==-dd[-1]
    R=[list(x)for x in L]+[B]
    c=cc+[p]
    V={():([O]*7,[O])}
    for k in range(1,5):
        for w in product('LY',repeat=k):
            x,q=V[w[1:]]
            V[w]=([dt(row,x)for row in R],I(q)) if w[0]=='L' else ([u*v for u,v in zip(c,x,strict=True)],[Z]+q)
            x,q=V[w]
            if k<=3:
                assert add(q,[dt(row,x)for row in D],-O)==[Z]*4
                assert x[-2]+x[-1]==2*ev(q,p)
    # Determine the genuine quartic decoder deficit and the effective midpoint pair.
    sigs={w:add(q,[dt(row,x)for row in D],-O) for w,(x,q) in V.items()if len(w)==4}
    S1=nd([Z,Z,O,O])
    S2=nd([Z,O,p,p])
    assert sigs[('Y',)*4][4]!=Z
    assert all(x[-2]+x[-1]-2*ev(q,p)==Z for w,(x,q) in V.items()if len(w)==4 and w[0]=='Y')
    w=('L','Y','Y','Y');x,q=V[w]
    assert x[-2]+x[-1]-2*ev(q,p)==alpha
    # L(Yd) = LYLY - LYYY/2, exact actual element, not a formal monomial.
    w=('L','Y','L','Y');x,q=V[w]
    w0=('L','Y','Y','Y');x0,q0=V[w0]
    assert x[-2]+x[-1]-(x0[-2]+x0[-1])/2-2*(ev(q,p)-ev(q0,p)/2)==beta
    W=('Y','Y','L','Y');W0=('Y','Y','Y','Y')
    line=add(sigs[W],sigs[W0],-Q(1,2))
    assert all(v==Z for v in line[4:]) and any(v!=Z for v in line[:4])
    assert all(ev(x,Z)==ev(x,O)==Z for x in sigs.values())
    pair=[[S1[i],S2[i]]for i in range(5)]
    found=[]
    for k,l in [(i,j)for i in range(5)for j in range(i+1,5)]:
        if pair[k][0]*pair[l][1]-pair[l][0]*pair[k][1]!=Z:
            found.extend([k,l]);break
    assert len(found)==2
    assert all(add(s(S1,u),S2,v)==q for q in sigs.values()
                for u,v in [sol([pair[i]for i in found],[q[i]for i in found])])
    mu=cardinal(ys)
    assert all(dt(mu,[y**j for y in ys])==Q(1,j+1)for j in range(12))
    if verbose:
        print('Lobatto scalar exact through degree eleven; actual combined old cubic frame full rank six')
        print('raw shared A has nonzero genuine quadratic defect; B defects opposite on all 15 original words through degree three')
        print('two independent original quartic primitive controls: L(Y^3), L(Y e); leading-clock old V4 already full plane')
        print('the true old plane includes Y(Y-1)(Y-1/2)^2, whose evaluation at the midpoint is zero')
    return R,D,V,mu,(A,B),B0
if __name__=='__main__':
    source()
