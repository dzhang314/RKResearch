"""Frozen sparse polynomial operation programs, exact IEEE conversion and RK map.

Only integer literal arithmetic, names, integer powers and division by a
nonzero power-of-two literal are accepted from the frozen RHS catalogue.
No external code execution is needed.
"""
import ast,json,math,struct
from pathlib import Path
from fractions import Fraction
import gmpy2 as G
Q=G.mpq
BASE=Path(__file__).resolve().parent
D=json.loads((BASE/'design.json').read_text())
METHODS=json.loads((BASE/'methods.json').read_text())
METHODS=dict(sorted(METHODS.items(),key=lambda v:v[1]['index']))
MODELS=json.loads((BASE/'models.json').read_text())
MOD={m['id']:m for m in MODELS}
FORMATS={32:(24,-126,127,8),64:(53,-1022,1023,11)}
def dump(path,z):Path(path).write_text(json.dumps(z,indent=1,sort_keys=True,allow_nan=False)+'\n')
def pow2(n):return Q(2)**n
def ispow2(x):
    q=Q(x);n=abs(int(q.numerator));d=int(q.denominator)
    return n!=0 and n&(n-1)==0 and d&(d-1)==0
def integer_even(n,d):
    a,r=divmod(n,d)
    return a+(2*r>d or (2*r==d and a%2!=0))
def floorlg(q):
    n,d=abs(int(q.numerator)),int(q.denominator);assert n
    e=n.bit_length()-d.bit_length()
    if e>=0:
        if n<(d<<e):e-=1
    elif (n<<-e)<d:e-=1
    return e
def bits_exact(x,fmt):
    """Independent integer RN-even conversion of a rational, full IEEE exponent range.

    Exact rational 0 is represented as positive zero; nonzero signs retained.
    """
    x=Q(x);p,emin,emax,k=FORMATS[fmt];sign=(1<<(fmt-1)) if x<0 else 0
    if not x:return sign
    x=abs(x);e=max(floorlg(x),emin);shift=p-1-e
    n,d=int(x.numerator),int(x.denominator)
    if shift>=0:n<<=shift
    else:d<<=-shift
    a=integer_even(n,d)
    if a>=1<<p:a>>=1;e+=1
    if e>emax:return sign|(((1<<k)-1)<<(p-1))
    if a<1<<(p-1):
        assert e==emin
        return sign|a
    return sign|((e-emin+1)<<(p-1))|(a-(1<<(p-1)))
def bits_q(n,fmt):
    p,emin,emax,k=FORMATS[fmt];a=n&((1<<(p-1))-1);b=(n>>(p-1))&((1<<k)-1)
    if b==(1<<k)-1:raise ValueError('nonfinite bits')
    x=Q(a+(1<<(p-1) if b else 0))*pow2((b+emin-1 if b else emin)-(p-1))
    return -x if n>>(fmt-1) else x
def bits_native(x,fmt):
    # x is already exactly representable in target format. The conversion
    # via Python double therefore cannot introduce a second rounding.
    return int.from_bytes(struct.pack('>f'if fmt==32 else '>d',float(x)),'big')
def mp_bits(n,fmt):
    if n==1<<(fmt-1):return G.mpfr('-0')
    return G.mpfr(bits_q(n,fmt))
def iszero(n,fmt):return n&((1<<(fmt-1))-1)==0
def samebits(a,b,fmt):return a==b or (iszero(a,fmt)and iszero(b,fmt))

def format_bits_q(x,fmt):return bits_q(bits_exact(x,fmt),fmt)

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

PROGS=[Program(z)for z in MODELS]

def table(z,fmt=None):
    V=Q if fmt is None else lambda x:format_bits_q(Q(x),fmt)
    def row(xs):return tuple((j,V(x))for j,x in enumerate(xs)if V(x))
    return tuple(row(r)for r in z['A']),row(z['b']),tuple(V(x)for x in z['c'])
def casttab(T,fn):
    A,b,c=T;return tuple(tuple((j,fn(a))for j,a in row)for row in A),tuple((j,fn(a))for j,a in b),tuple(fn(x)for x in c)
def normal_sum(row,k,d,z,fn):
    if not row:return (z,)*d
    r=list((z,)*d)
    for j,a in row:
        v=k[j]
        for m in range(d):r[m]=fn(a,v[m],r[m])
    return tuple(r)
def step(T,prog,t,y,h,policy=0,zero=None,fma=None,consts=None,trace=False):
    """Same primitive arithmetic graph as native solver. trace returns stage inputs."""
    A,b,c=T;d=len(y);z=type(h)(0) if zero is None else zero
    fp=fma or G.fma
    def muladd(a,b,s):return fp(a,b,s)if policy&1 else a*b+s
    def update(a,b,s):return fp(a,b,s)if policy&2 else a*b+s
    k=[];Z=[]
    for i,row in enumerate(A):
        r=normal_sum(row,k,d,z,muladd)
        v=tuple(update(h,x,yy)for x,yy in zip(r,y))if row else tuple(y)
        t_i=update(h,c[i],t)if prog.has_time and c[i]!=0 else t
        kk=prog.calc(t_i,v,consts);k.append(kk)
        if trace:Z.append((t_i,v,kk))
    s=normal_sum(b,k,d,z,muladd)
    inc=tuple(h*x for x in s)
    out=tuple(update(h,x,yy)for x,yy in zip(s,y))if policy&2 else tuple(yy+xx for xx,yy in zip(inc,y))
    return (inc,out,Z)if trace else (inc,out)
def cases(fmt,global_mode=False):
    if not global_mode:
        for m in MODELS:
            for v in METHODS.values():
                for a,h in enumerate(m['stepDesign']):
                    for st in m['states']:
                        yield (m,v,a,st,1,format_bits_q(Q(h),fmt))
    else:
        o=D['globalDesign']
        for n in o['modelIDs']:
            m=MOD[n]
            for name in o['methods']:
                v=METHODS[name]
                for a,N in enumerate(o['steps']):
                    for j in o['stateIDs']:
                        yield (m,v,a,m['states'][j],N,format_bits_q(Q(o['target'])/N,fmt))
def inputs(st,fmt):
    return format_bits_q(Q(st['t']),fmt),tuple(format_bits_q(Q(x),fmt)for x in st['y'])

def native_rhs_header():
    z=['// Generated by common.py from frozen exact RHS arithmetic programs.',
       'template<class T> void rhs(int model,T t,const std::vector<T>& y,std::vector<T>& k){',
       '  switch(model){']
    for i,p in enumerate(PROGS):z.extend([f'case {i}: {{',p.cpp(),'break; }'])
    z+=['default: throw std::runtime_error("bad model"); }}',
         'bool timed(int m){return '+' || '.join(f'm=={i}'for i,p in enumerate(PROGS)if p.has_time)+';}',
         'int dim(int m){ constexpr int d[]={'+','.join(str(p.d)for p in PROGS)+'}; return d[m];}']
    return '\n'.join(z)+'\n'
