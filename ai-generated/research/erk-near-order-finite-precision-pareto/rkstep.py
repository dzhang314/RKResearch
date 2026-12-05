"""Fixed polynomial operation DAG from published IEEE packet."""
import ast,math
import gmpy2 as G
from families import Q,power as ispow2,grouped_repr
class Program:
    def __init__(self,z):
        vs=z['variables'];self.d=d=len(vs)
        self.ops=[('input',i)for i in range(d+1)]
        self.env=dict(zip(vs+['t'],range(d+1)))
        self.intern={}
        self.const={}
        self.has_time=False
        for k,expr in z['aux']:
            assert k not in self.env
            self.env[k]=self.parse(ast.parse(expr,mode='eval').body)
        self.outputs=[self.parse(ast.parse(e,mode='eval').body)for e in z['equations']]
        self.names=vs
    def emit(self,op,*a):
        key=(op,)+a
        if key not in self.intern:
            self.intern[key]=len(self.ops);self.ops.append(key)
        return self.intern[key]
    def integer(self,k):
        a=self.emit('const',int(k));self.const[a]=int(k);return a
    def parse(self,v):
        if isinstance(v,ast.Constant):
            assert type(v.value)==int
            return self.integer(v.value)
        if isinstance(v,ast.Name):
            if v.id=='t':self.has_time=True
            return self.env[v.id]
        if isinstance(v,ast.UnaryOp):
            x=self.parse(v.operand)
            if isinstance(v.op,ast.UAdd):return x
            assert isinstance(v.op,ast.USub)
            if x in self.const:return self.integer(-self.const[x])
            return self.emit('neg',x)
        assert isinstance(v,ast.BinOp),ast.dump(v)
        a=self.parse(v.left)
        if isinstance(v.op,ast.Pow):
            assert isinstance(v.right,ast.Constant)and 0<=v.right.value<=8
            n=v.right.value
            if n==0:return self.integer(1)
            b=a
            for k in range(n-1):b=self.emit('mul',b,a)
            return b
        b=self.parse(v.right)
        op={ast.Add:'add',ast.Sub:'sub',ast.Mult:'mul',ast.Div:'div'}[type(v.op)]
        if op=='div':assert b in self.const and ispow2(self.const[b])
        return self.emit(op,a,b)
    def calc(self,t,y,consts=None,all_values=False):
        v=list(y)+[t]
        for op,*a in self.ops[self.d+1:]:
            if op=='const':v.append(consts(a[0])if consts else a[0]);continue
            x=v[a[0]]
            if op=='neg':v.append(-x);continue
            y=v[a[1]]
            if op=='add':r=x+y
            elif op=='sub':r=x-y
            elif op=='mul':r=x*y
            else:r=x/y
            v.append(r)
        out=tuple(v[i]for i in self.outputs)
        return (out,v)if all_values else out
    def cpp(self):
        d=self.d
        z=[f'const T v{i}=y[{i}];'for i in range(d)]+[f'const T v{d}=t;']
        for j,(op,*a)in enumerate(self.ops[d+1:],d+1):
            if op=='const':rhs=f'T({a[0]})'
            elif op=='neg':rhs=f'-v{a[0]}'
            else:rhs=f'v{a[0]}'+{'add':'+','sub':'-','mul':'*','div':'/'}[op]+f'v{a[1]}'
            z.append(f'const T v{j}={rhs};')
        for i,j in enumerate(self.outputs):z.append(f'k[{i}]=v{j};')
        return '\n    '.join(z)

def cast(T):
 A,b=T
 return tuple(tuple(G.mpfr(x)for x in row)for row in A),tuple(map(G.mpfr,b))
def rawrep(T):
 A,b=T
 return tuple(tuple((j,a)for j,a in enumerate(r)if a)for r in A),tuple((j,a)for j,a in enumerate(b)if a)
def runraw(T,P,y,h):
 A,b=T;d=len(y);zero=G.mpfr(0);K=[]
 for row in A:
  if not row:Y=y
  else:
   v=[zero]*d
   for j,a in row:
    w=K[j]
    for i in range(d):v[i]+=a*w[i]
   Y=tuple(x+h*r for x,r in zip(y,v))
  K.append(P.calc(zero,Y))
 v=[zero]*d
 for j,a in b:
  for i in range(d):v[i]+=a*K[j][i]
 return tuple(h*z for z in v)
def rungroup(T,P,y,h):
 A,b=T;d=len(y);zero=G.mpfr(0);K=[]
 for row in A:
  if not row:Y=y
  elif len(row)==1:Y=tuple(x+h*(row[0]*v)for x,v in zip(y,K[0]))
  else:
   s,a,*r=row;v=[s*x+a*(z-x)for x,z in zip(K[0],K[1])]
   for j,c in enumerate(r,2):
    if c:
     for i in range(d):v[i]+=c*K[j][i]
   Y=tuple(x+h*r for x,r in zip(y,v))
  K.append(P.calc(zero,Y))
 v=[zero]*d
 for j,a in enumerate(b[:-2]):
  if a:
   for i in range(d):v[i]+=a*K[j][i]
 s,a=b[-2:]
 for i in range(d):v[i]+=s*K[-2][i]+a*(K[-1][i]-K[-2][i])
 return tuple(h*z for z in v)
