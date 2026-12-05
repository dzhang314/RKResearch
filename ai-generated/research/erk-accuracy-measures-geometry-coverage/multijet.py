"""Square-free multivariate jets for mixed directional derivatives.
The coefficient of the full mask in f(y+sum_i epsilon_i v_i), epsilon_i²=0,
is D^k f(y)[v_1,...,v_k]. Arithmetic DSL admits no nonnumerical operations."""
import ast,math
from functools import lru_cache
import numpy as np
@lru_cache(None)
def conv_indices(n):
    L=[];R=[];M=[]
    for m in range(1<<n):
        s=m
        while True:
            L.append(s);R.append(m^s);M.append(m)
            if not s:break
            s=(s-1)&m
    return tuple(np.array(a,int) for a in (L,R,M))
class Jet:
    __slots__=('n','a')
    def __init__(self,n,a):
        self.n=n;self.a=np.asarray(a,float)
    def cast(self,b):
        if isinstance(b,Jet):assert self.n==b.n;return b
        a=np.zeros_like(self.a);a[0]=float(b);return Jet(self.n,a)
    def __add__(self,b):
        if isinstance(b,Jet):return Jet(self.n,self.a+b.a)
        a=self.a.copy();a[0]+=b;return Jet(self.n,a)
    __radd__=__add__
    def __neg__(self):return Jet(self.n,-self.a)
    def __sub__(self,b):return self+(-b)
    def __rsub__(self,b):return (-self)+b
    def __mul__(self,b):
        if not isinstance(b,Jet):return Jet(self.n,self.a*b)
        i,j,m=conv_indices(self.n);return Jet(self.n,np.bincount(m,weights=self.a[i]*b.a[j],minlength=len(self.a)))
    __rmul__=__mul__
    def __truediv__(self,b):return self*power(b,-1) if isinstance(b,Jet) else Jet(self.n,self.a/b)
    def __rtruediv__(self,b):return b*power(self,-1)
    def __pow__(self,k):
        assert isinstance(k,int)
        if k<0:return power(self,k)
        w=self.cast(1);z=self
        while k:
            if k&1:w=w*z
            k//=2
            if k:z=z*z
        return w
    def compose(self,co):
        delta=self.a.copy();delta[0]=0;delta=Jet(self.n,delta)
        w=self.cast(co[-1])
        for c in reversed(co[:-1]):w=w*delta+c
        return w
def unary(x,name):
    fn=getattr(math,name)
    if not isinstance(x,Jet):return fn(x)
    a=x.a[0];n=x.n
    if name=='exp':return x.compose([math.exp(a)/math.factorial(k) for k in range(n+1)])
    if name=='sin':
        co=(math.sin(a),math.cos(a),-math.sin(a),-math.cos(a))
        return x.compose([co[k%4]/math.factorial(k) for k in range(n+1)])
    if name=='cos':
        co=(math.cos(a),-math.sin(a),-math.cos(a),math.sin(a))
        return x.compose([co[k%4]/math.factorial(k) for k in range(n+1)])
    if name=='sqrt':return power(x,.5)
    if name=='cosh':return (unary(x,'exp')+unary(-x,'exp'))/2
    if name=='tanh':
        # Use stable sign branch at the base point.
        e=unary(-2*x,'exp') if a>=0 else unary(2*x,'exp')
        return (1-e)/(1+e) if a>=0 else (e-1)/(e+1)
    raise ValueError(name)
def power(x,k):
    if not isinstance(x,Jet):return x**k
    a=x.a[0];co=[a**k]
    for j in range(1,x.n+1):co.append(co[-1]*(k-j+1)/(j*a))
    return x.compose(co)
FUNC={name:(lambda x,n=name:unary(x,n)) for name in ('sin','cos','exp','sqrt','cosh','tanh')}
SAFE=(ast.Expression,ast.Name,ast.Load,ast.Constant,ast.Call,ast.BinOp,ast.UnaryOp,ast.UAdd,ast.USub,ast.Pow,ast.Add,ast.Sub,ast.Mult,ast.Div)
def compile_case(s):
    names=s['variables'];aux=[];use_time=False
    allowed=set(names)|{'t'}|set(FUNC)
    def check(st):
        nonlocal use_time
        a=ast.parse(st,mode='eval')
        for n in ast.walk(a):
            if not isinstance(n,SAFE):raise ValueError((s['id'],n))
            if isinstance(n,ast.Name):
                if n.id not in allowed:raise ValueError((s['id'],n.id))
                if n.id=='t' and 't' not in names:use_time=True
            if isinstance(n,ast.Call):
                assert isinstance(n.func,ast.Name) and n.func.id in FUNC and len(n.args)==1 and not n.keywords
            if isinstance(n,ast.Constant):assert type(n.value) is int
        return compile(a,'<scalar numerical expression>','eval')
    for k,e in s['aux']:
        aux.append((k,check(e)));allowed.add(k)
    eq=[check(e) for e in s['equations']]
    glob={'__builtins__':{},**FUNC}
    def field(y):
        env=dict(zip(names,y))
        env['t']=y[-1] if use_time else 0. # clock is augmented only when used
        for k,e in aux:env[k]=eval(e,glob,env)
        vals=[eval(e,glob,env) for e in eq]
        return vals+[1] if use_time else vals
    return field,use_time
def derivatives(field,y):
    y=np.array(y,float);d=len(y)
    @lru_cache(None)
    def F(t):
        if not t:return np.array(field(y),float)
        v=list(map(F,t));n=len(v)
        scale=[float(np.max(np.abs(z))) for z in v]
        if not all(scale):return np.zeros_like(y)
        z=[]
        for j in range(d):
            a=np.zeros(1<<n,float);a[0]=y[j]
            for i,vi in enumerate(v):a[1<<i]=vi[j]/scale[i]
            z.append(Jet(n,a))
        out=np.array([q.a[-1] if isinstance(q,Jet) else 0. for q in field(z)],float)*math.prod(scale)
        if not np.all(np.isfinite(out)):raise FloatingPointError((t,out))
        return out
    return F
def sanity():
    # All directions can repeat, and the mixed coefficient has no leftover k!.
    u=np.array([1.25,-.5]);v=np.array([.5,1.]);coef=np.array([2.,-1.]);t=.2
    for n in range(1,9):
        ds=[u if j%2 else v for j in range(n)]
        z=[]
        for j in range(2):
            a=np.zeros(1<<n);a[0]=.125
            for k,w in enumerate(ds):a[1<<k]=w[j]
            z.append(Jet(n,a))
        q=unary(sum(a*x for a,x in zip(coef,z)),'exp').a[-1]
        ref=math.exp(.125*sum(coef))*math.prod(float(coef@w) for w in ds)
        assert abs(q-ref)<1e-12*(1+abs(ref))
    print('Mixed derivative controls passed for valencies 1 through 8.')
if __name__=='__main__':sanity()
