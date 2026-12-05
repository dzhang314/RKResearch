"""Streaming Taylor coefficients of the frozen real analytic mathematical DSL."""
import ast
import gmpy2 as G
from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
Q=G.mpq
LIMIT=G.mpz(2)**1024
class DomainGuard(Exception):pass

def guard(x):
    if not G.is_finite(x) or abs(x)>LIMIT:raise DomainGuard('nonfinite or magnitude guard')
    return x

class Program:
    def __init__(self,spec):
        self.d=len(spec['variables'])
        self.ops=[('input',i) for i in range(self.d+1)]
        self.names=spec['variables'];self.env=dict(zip(self.names+['t'],range(self.d+1)))
        self.intern={}
        for key,expr in spec['aux']:
            assert key not in self.env
            self.env[key]=self.parse(ast.parse(expr,mode='eval').body)
        self.outputs=tuple(self.parse(ast.parse(expr,mode='eval').body)for expr in spec['equations'])
    def emit(self,op,*a):
        key=(op,)+a
        if key not in self.intern:
            self.intern[key]=len(self.ops);self.ops.append(key)
        return self.intern[key]
    def const(self,n):
        assert type(n) is int
        return self.emit('const',n)
    def power(self,x,n):
        if n<0:return self.emit('div',self.const(1),self.power(x,-n))
        if n==0:return self.const(1)
        if n==1:return x
        a=self.power(x,n//2);b=self.emit('mul',a,a)
        return self.emit('mul',b,x)if n%2 else b
    def fn(self,name,x):
        if name=='sin':return self.emit('sincos',x)
        if name=='cos':return self.emit('cos-of',self.emit('sincos',x))
        if name in ('exp','sqrt'):return self.emit(name,x)
        if name=='cosh':
            a=self.emit('exp',x);b=self.emit('exp',self.emit('neg',x))
            return self.emit('div',self.emit('add',a,b),self.const(2))
        if name=='tanh':
            a=self.emit('exp',self.emit('mul',self.const(2),x))
            return self.emit('div',self.emit('sub',a,self.const(1)),self.emit('add',a,self.const(1)))
        raise ValueError(name)
    def parse(self,v):
        if isinstance(v,ast.Constant):assert type(v.value)is int;return self.const(v.value)
        if isinstance(v,ast.Name):return self.env[v.id]
        if isinstance(v,ast.UnaryOp):
            x=self.parse(v.operand)
            if isinstance(v.op,ast.UAdd):return x
            assert isinstance(v.op,ast.USub)
            return self.emit('neg',x)
        if isinstance(v,ast.Call):
            assert isinstance(v.func,ast.Name)and len(v.args)==1 and not v.keywords
            return self.fn(v.func.id,self.parse(v.args[0]))
        assert isinstance(v,ast.BinOp),ast.dump(v)
        a=self.parse(v.left)
        if isinstance(v.op,ast.Pow):
            vv=v.right
            if isinstance(vv,ast.Constant):n=vv.value
            else:assert isinstance(vv,ast.UnaryOp)and isinstance(vv.op,ast.USub)and isinstance(vv.operand,ast.Constant);n=-vv.operand.value
            assert type(n)is int and abs(n)<=16
            return self.power(a,n)
        b=self.parse(v.right)
        op={ast.Add:'add',ast.Sub:'sub',ast.Mult:'mul',ast.Div:'div'}[type(v.op)]
        return self.emit(op,a,b)
    def tape(self):return Tape(self)

class Tape:
    """Each push appends one known coefficient for each input, evaluating that order once."""
    def __init__(self,P):
        self.P=P;self.V=[[]for _ in P.ops];self.cos={};self.n=0;self.ops=0;self.trans=0
    def push(self,y,t,check=True):
        P=self.P;n=self.n;zero=type(y[0])(0);V=self.V
        for i,x in enumerate((*y,t)):V[i].append(x)
        for j,(op,*args) in enumerate(P.ops[P.d+1:],P.d+1):
            Z=V[j]
            if op=='const':v=zero+args[0]if not n else zero
            elif op=='cos-of':v=self.cos[args[0]][n]
            else:
                a=V[args[0]]
                if op=='neg':v=-a[n];self.ops+=1
                elif op in ('add','sub','mul','div'):
                    b=V[args[1]]
                    if op=='add':v=a[n]+b[n];self.ops+=1
                    elif op=='sub':v=a[n]-b[n];self.ops+=1
                    elif op=='mul':
                        v=a[0]*b[n]
                        for i in range(1,n+1):v+=a[i]*b[n-i]
                        self.ops+=2*n+1
                    else:
                        if not b[0]:raise DomainGuard('zero denominator')
                        if n:
                            s=b[1]*Z[n-1]
                            for i in range(2,n+1):s+=b[i]*Z[n-i]
                            v=(a[n]-s)/b[0];self.ops+=2*n+1
                        else:v=a[0]/b[0];self.ops+=1
                elif op=='exp':
                    if not n:v=G.exp(a[0]);self.trans+=1
                    else:
                        s=a[1]*Z[n-1];self.ops+=1
                        for i in range(2,n+1):s+=i*a[i]*Z[n-i];self.ops+=3
                        v=s/n;self.ops+=1
                elif op=='sqrt':
                    if not n:
                        if a[0]<=0:raise DomainGuard('sqrt not strictly positive')
                        v=G.sqrt(a[0]);self.trans+=1
                    else:
                        den=2*Z[0]
                        if not den:raise DomainGuard('sqrt zero derivative denominator')
                        if n==1:v=a[n]/den;self.ops+=2
                        else:
                            s=Z[1]*Z[n-1]
                            for i in range(2,n):s+=Z[i]*Z[n-i]
                            v=(a[n]-s)/den;self.ops+=2*n
                else:
                    assert op=='sincos'
                    if not n:
                        v,w=G.sin_cos(a[0]);self.cos[j]=[w];self.trans+=1
                    else:
                        C=self.cos[j]
                        ss=a[1]*C[n-1];cc=-a[1]*Z[n-1];self.ops+=3
                        for i in range(2,n+1):
                            z=i*a[i];ss+=z*C[n-i];cc-=z*Z[n-i];self.ops+=5
                        v=ss/n;w=cc/n;self.ops+=2;C.append(w)
                        if check:guard(w)
            if check:guard(v)
            Z.append(v)
        self.n+=1
        return tuple(V[i][n]for i in P.outputs)

def taylor_step(P,t,y,h,N,check=True):
    """Time Taylor recurrence from one streaming coefficient per grade."""
    tape=P.tape();z=type(y[0])(0);s=list(y);v=tuple(y)
    for n in range(N):
        f=tape.push(v,t if n==0 else h if n==1 else z,check)
        v=tuple(h*w/(n+1)for w in f)
        s=[a+b for a,b in zip(s,v)]
    return tuple(s)
