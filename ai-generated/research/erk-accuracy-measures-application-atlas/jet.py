"""Trusted mathematical DSL, MPFR and truncated time Taylor series. No external code execution."""
import ast,math
import gmpy2 as G
from fractions import Fraction as F
def num(s):r=F(str(s));return G.mpfr(G.mpq(r.numerator,r.denominator))
class J:
    def __init__(self,a):self.a=a
    def C(self,x):return x if isinstance(x,J) else J([x]+[0]*(len(self.a)-1))
    def __add__(s,x):return J([a+b for a,b in zip(s.a,s.C(x).a)])
    __radd__=__add__
    def __neg__(s):return J([-a for a in s.a])
    def __sub__(s,x):return s+-s.C(x)
    def __rsub__(s,x):return x+-s
    def __mul__(s,x):
        if not isinstance(x,J):return J([a*x for a in s.a])
        a,b=s.a,x.a;return J([sum(a[i]*b[k-i] for i in range(k+1)) for k in range(len(a))])
    __rmul__=__mul__
    def __truediv__(s,x):
        if not isinstance(x,J):return J([dz(a,x) for a in s.a])
        a,b=s.a,x.a;out=[]
        for k in range(len(a)):out.append(dz(a[k]-sum(b[j]*out[k-j] for j in range(1,k+1)),b[0]))
        return J(out)
    def __rtruediv__(s,x):return s.C(x)/s
    def __pow__(s,n):
        assert isinstance(n,int)
        if n<0:return 1/(s**(-n))
        w=s.C(1);z=s
        while n:
            if n%2:w=w*z
            n//=2
            if n:z=z*z
        return w
def dz(a,b):return G.mpfr(a)/b if isinstance(a,int) and isinstance(b,int) else a/b
def exp(x):
    if not isinstance(x,J):return G.exp(x)
    a=x.a;out=[G.exp(a[0])]
    for k in range(1,len(a)):out.append(sum(j*a[j]*out[k-j] for j in range(1,k+1))/k)
    return J(out)
def sc(x):
    a=x.a;v,w=G.sin_cos(a[0]);s=[v];c=[w]
    for k in range(1,len(a)):
        sk=sum(j*a[j]*c[k-j] for j in range(1,k+1))/k
        ck=-sum(j*a[j]*s[k-j] for j in range(1,k+1))/k
        s.append(sk);c.append(ck)
    return J(s),J(c)
def sin(x):return sc(x)[0] if isinstance(x,J) else G.sin(x)
def cos(x):return sc(x)[1] if isinstance(x,J) else G.cos(x)
def sqrt(x):
    if not isinstance(x,J):return G.sqrt(x)
    a=x.a;out=[G.sqrt(a[0])]
    for k in range(1,len(a)):out.append((a[k]-sum(out[i]*out[k-i] for i in range(1,k)))/(2*out[0]))
    return J(out)
def cosh(x):return (exp(x)+exp(-x))/2 if isinstance(x,J) else G.cosh(x)
def tanh(x):
    if not isinstance(x,J):return G.tanh(x)
    a=exp(2*x);return (a-1)/(a+1)
fun={'dz':dz,'sin':sin,'cos':cos,'sqrt':sqrt,'exp':exp,'tanh':tanh,'cosh':cosh}
class Arithmetic(ast.NodeTransformer):
    def visit_BinOp(self,n):
        self.generic_visit(n)
        if isinstance(n.op,ast.Div):return ast.copy_location(ast.Call(ast.Name('dz',ast.Load()),[n.left,n.right],[]),n)
        return n
def compile_model(sp):
    vs=sp['variables'];aux=sp['aux'];src='def field(t,x):\n '+','.join(vs)+(',' if len(vs)==1 else '')+'=x\n'
    allowed=set(vs)|{'t'}|set(fun)
    def checked(expr):
        n=ast.parse(expr,mode='eval')
        for a in ast.walk(n):
            assert isinstance(a,(ast.Expression,ast.Name,ast.Load,ast.Constant,ast.Call,ast.BinOp,ast.UnaryOp,ast.UAdd,ast.USub,ast.Pow,ast.Add,ast.Sub,ast.Mult,ast.Div)),(sp['id'],a)
            if isinstance(a,ast.Name):assert a.id in allowed,(sp['id'],a.id)
            if isinstance(a,ast.Call):assert isinstance(a.func,ast.Name) and a.func.id in fun and len(a.args)==1 and not a.keywords
            if isinstance(a,ast.Constant):assert isinstance(a.value,int)
        return expr
    for key,expr in aux:
        assert key.isidentifier() and key not in allowed
        src+=' '+key+'='+checked(expr)+'\n';allowed.add(key)
    src+=' return ('+','.join(checked(e) for e in sp['equations'])+',)\n'
    env={'__builtins__':{},**fun};exec(compile(ast.fix_missing_locations(Arithmetic().visit(ast.parse(src))),'<numeric RHS>','exec'),env);return env['field']
def taylor(f,t,y,h,K):
    d=len(y);a=[[v] for v in y]
    for k in range(K):
        tj=J([t]+([h]+[0]*(k-1) if k else []))
        v=f(tj,[J(z) for z in a])
        for i,p in enumerate(v):
            q=p.a[k] if isinstance(p,J) else (p if not k else 0)
            a[i].append(h*q/(k+1))
    return tuple(map(sum,a))
