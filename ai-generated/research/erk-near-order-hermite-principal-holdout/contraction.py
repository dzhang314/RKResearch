#!/usr/bin/env python3
"""Signed principal error by heavy-child recurrence and analytic directional jets."""
from pathlib import Path
import sys,ast
import gmpy2 as G
Q=G.mpq;HERE=Path(__file__).resolve().parent
PRO=HERE.parent/'erk-near-order-hermite-principal-profile'
if not PRO.exists():PRO=HERE.parent/'hermite-principal-profile'
sys.path.insert(0,str(PRO))
from profile import tableau,terminal,predicted
from run_analytic import Program,DomainGuard,guard
from series_tape import taylor_step

def vadd(a,b):return tuple(x+y for x,y in zip(a,b))
def vsub(a,b):return tuple(x-y for x,y in zip(a,b))
def vscale(a,q):return tuple(x*q for x in a)
def mul(a,b,n):
    return [sum((a[j]*b[k-j]for j in range(k+1)),0)for k in range(n+1)]
def quot(a,b,n):
    assert b[0]
    z=[]
    for k in range(n+1):
        z.append((a[k]-sum((b[j]*z[k-j]for j in range(1,k+1)),0))/b[0])
    return z
def ssub(a,b):return [x-y for x,y in zip(a,b)]

class AnalyticProgram(Program):
    """Same checked scalar-expression grammar, with log and exact integer powers."""
    def fn(self,name,x):
        if name=='log':return self.emit('log',x)
        return super().fn(name,x)
    def parse(self,v):
        if (isinstance(v,ast.BinOp)and isinstance(v.op,ast.Pow)
          and isinstance(v.left,ast.Constant)and type(v.left.value)is int
          and isinstance(v.right,ast.Constant)and type(v.right.value)is int
          and 0<=v.right.value<=128):
            return self.const(v.left.value**v.right.value)
        return super().parse(v)
    def tape(self):return JetStream(self)

class JetStream:
    """Independent streaming evaluator; no coefficient recovery by differences."""
    def __init__(self,P):
        self.P=P;self.V=[[]for _ in P.ops];self.cos={};self.n=0
    def push(self,y,t,check=True):
        P=self.P;k=self.n;Z=self.V;z=type(y[0])(0)
        for i,v in enumerate((*y,t)):Z[i].append(v)
        for i,(op,*idx)in enumerate(P.ops[P.d+1:],P.d+1):
            out=Z[i]
            if op=='const':v=z+idx[0]if not k else z
            elif op=='cos-of':v=self.cos[idx[0]][k]
            else:
                a=Z[idx[0]]
                if op=='neg':v=-a[k]
                elif op in ('add','sub','mul','div'):
                    b=Z[idx[1]]
                    if op=='add':v=a[k]+b[k]
                    elif op=='sub':v=a[k]-b[k]
                    elif op=='mul':v=sum((a[j]*b[k-j]for j in range(k+1)),z)
                    else:
                        if not b[0]:raise DomainGuard('zero denominator')
                        v=(a[k]-sum((b[j]*out[k-j]for j in range(1,k+1)),z))/b[0]
                elif op=='log':
                    if a[0]<=0:raise DomainGuard('log nonpositive')
                    if k==0:v=G.log(a[0])
                    else:v=(k*a[k]-sum((a[j]*(k-j)*out[k-j]for j in range(1,k)),z))/(k*a[0])
                elif op=='exp':
                    v=G.exp(a[0])if k==0 else sum((j*a[j]*out[k-j]for j in range(1,k+1)),z)/k
                elif op=='sqrt':
                    if a[0]<=0:raise DomainGuard('sqrt nonpositive')
                    v=G.sqrt(a[0])if k==0 else (a[k]-sum((out[j]*out[k-j]for j in range(1,k)),z))/(2*out[0])
                else:
                    assert op=='sincos'
                    if k==0:v,w=G.sin_cos(a[0]);self.cos[i]=[w]
                    else:
                        c=self.cos[i]
                        v=sum((j*a[j]*c[k-j]for j in range(1,k+1)),z)/k
                        w=-sum((j*a[j]*out[k-j]for j in range(1,k+1)),z)/k
                        c.append(w)
                    if check:guard(w)
            if check:guard(v)
            out.append(v)
        self.n+=1
        return tuple(Z[i][k]for i in P.outputs)

def directional(P,T,s,n):
    """Coefficient vectors of D_y f(t+h,Y(h)) s, via a first-order dual jet."""
    z=type(s[0])(0);D=[[z]*(n+1)for _ in P.ops];V=T.V
    for i,v in enumerate(s):D[i][0]=v
    for i,(op,*idx)in enumerate(P.ops[P.d+1:],P.d+1):
        if op=='const':continue
        if op=='cos-of':
            j=idx[0];a=P.ops[j][1]
            D[i]=[-v for v in mul(V[j],D[a],n)]
            continue
        a=idx[0];d=D[a]
        if op=='neg':D[i]=[-v for v in d]
        elif op=='add':D[i]=[v+w for v,w in zip(d,D[idx[1]])]
        elif op=='sub':D[i]=ssub(d,D[idx[1]])
        elif op=='mul':
            b=idx[1]
            D[i]=[v+w for v,w in zip(mul(V[a],D[b],n),mul(V[b],d,n))]
        elif op=='div':
            b=idx[1];D[i]=quot(ssub(d,mul(V[i],D[b],n)),V[b],n)
        elif op=='log':D[i]=quot(d,V[a],n)
        elif op=='exp':D[i]=mul(V[i],d,n)
        elif op=='sqrt':D[i]=quot(d,[2*v for v in V[i]],n)
        else:
            assert op=='sincos';D[i]=mul(T.cos[i],d,n)
    return [tuple(D[i][k]for i in P.outputs)for k in range(n+1)]

def true_coeff(P,t,y,n):
    T=P.tape();ys=[tuple(y)];z=type(y[0])(0)
    for k in range(n):
        f=T.push(ys[-1],t if k==0 else z+1 if k==1 else z)
        ys.append(vscale(f,1/Q(k+1) if type(z)is G.mpq else G.mpfr(1)/(k+1)))
    return ys

def principal(P,t,y,p,terms,ys=None):
    """Signed method-minus-true local error coefficient of h^(p+1)."""
    r=(p-1)//2 if p%2 else (p-2)//2;n=p+1;z=type(y[0])(0);zero=(z,)*P.d
    if ys is None:ys=true_coeff(P,t,y,n)
    T=P.tape();Gv=[T.push(ys[k]if k<=r else zero,t if k==0 else z+1 if k==1 else z)for k in range(n)]
    cast=type(z);terms={j:cast(q)for j,q in terms.items()}
    Z=[zero];J={}
    if p%2==0:
        U=vscale(directional(P,T,ys[r+1],0)[0],cast(Q(1,r+2)))
        B=P.tape();B.push(y,t);B.push(ys[r+1],z);halfH=B.push(zero,z)
    for k in range(1,n+1):
        v=vscale(Gv[k-1],terms['small'])
        for m in range(r+1,k):
            v=vadd(v,J[m][k-1-m])
        if p%2==0 and k==n:v=vadd(v,vscale(halfH,terms['double']))
        Z.append(vscale(v,cast(Q(1,k))))
        if r+1<=k<n:
            if k==r+1:s=vscale(ys[k],terms['chain'if p%2 else 'one'])
            elif p%2==0 and k==r+2:
                s=vadd(vscale(vsub(ys[k],U),terms['oneSmall']),vscale(U,terms['chain']))
            else:s=vscale(Z[k],cast(-Q(k,n-k)))
            J[k]=directional(P,T,s,n-1-k)
    return Z[-1]

if __name__=='__main__':
    # Independent multivariate partial derivatives of one exact polynomial field.
    from core import trees,fac,sym,size
    from math import prod,factorial
    from functools import cache
    P=AnalyticProgram(dict(variables=['x','y'],aux=[],equations=[
      '1+x+2*y+x*x-x*y+2*y*y+x*x*y-y**3+x**4+t*x',
      '2-x+y-x*x+2*x*y+y*y+x*y*y+2*x**3-x*y**3+t*y']))
    # Autonomous augmentation by t'=1. Monomials (coefficient,x power,y power,time power).
    F=(((1,0,0,0),(1,1,0,0),(2,0,1,0),(1,2,0,0),(-1,1,1,0),(2,0,2,0),(1,2,1,0),(-1,0,3,0),(1,4,0,0),(1,1,0,1)),
       ((2,0,0,0),(-1,1,0,0),(1,0,1,0),(-1,2,0,0),(2,1,1,0),(1,0,2,0),(1,1,2,0),(2,3,0,0),(-1,1,3,0),(1,0,1,1)),
       ((1,0,0,0),))
    x=(Q(1,3),Q(-2,5),Q(1,7));z0=(Q(0),)*3
    @cache
    def parti(a):
        return tuple(sum((Q(c)*prod(factorial(e)//factorial(e-v)*xx**(e-v)for e,v,xx in zip(ex,a,x))
               for c,*ex in row if all(e>=v for e,v in zip(ex,a))),Q(0))for row in F)
    @cache
    def diff(t):
        from itertools import product
        if len(t)>4:return z0
        u=[diff(w)for w in t];s=z0
        for inds in product(range(3),repeat=len(t)):
            q=prod((v[i]for v,i in zip(u,inds)),start=Q(1))
            if q:s=vadd(s,vscale(parti(tuple(inds.count(i)for i in range(3))),q))
        return s
    for p in range(5,10):
        ys=true_coeff(P,x[2],x[:2],p+1)
        for k in range(1,p+2):
            s=z0
            for t in trees(k):s=vadd(s,vscale(diff(t),Q(1,fac(t)*sym(t))))
            assert s[:2]==ys[k]
        for variant in ('original','centered'):
            terms=terminal(p,variant);u=principal(P,x[2],x[:2],p,terms,ys)
            s=z0
            for t in trees(p+1):s=vadd(s,vscale(diff(t),predicted(t,p,terms)/fac(t)/sym(t)))
            assert s[:2]==u,(p,variant)
        print(p,'exact rational augmented nonautonomous tree contraction matches both profiles',flush=True)
