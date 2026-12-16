#!/usr/bin/env python3
"""Transfer the audited early banks at the one-late cubic and mixed sextic.

Arguments: tracked dirk14-external-clock-replay.py and 'sole' or 'mixed'.
No candidate clock is rounded, and no guard is tested only at finite-field
base roots: every irreducible residue factor is used in its own field.
"""
from itertools import combinations,permutations
from math import prod
from pathlib import Path
from runpy import run_path
from sys import argv
import ast
import sympy as sym

mode=argv[2]
assert mode in ('sole','mixed')
p,R = ((5000321,[663161,903026,1421973,3578349,4097296,4337161]) if mode=='sole'
       else (5001299,[476834,1980542,2127530,2873770,3020758,4524466]))
exterior=Path(argv[1])
bank=run_path(str(exterior))
src=exterior.read_text()
I,hull,ev,card,J,det,trace,ph=bank['helpers'](p,R)
assert {(1-x)%p for x in R}==set(R)
prime=p
inv=I
def scale(f,z):return [a*z%p for a in f]
def add(*polys):
    out=[0]*max(map(len,polys))
    for f in polys:
        for j,c in enumerate(f):out[j]=(out[j]+c)%p
    return out
def power_moment(k,x):return x**(k+1)*I(k+1)%p
def taps(S,rhs):return {x:sum(a*b for a,b in zip(card(S,x),rhs))*I(x)%p for x in S}

if mode=='sole':
    T=ast.parse(src)
    N=next(j for j in T.body if isinstance(j,ast.FunctionDef) and j.name=='check_exterior_two_receiver')
    n=next(j for j in N.body if isinstance(j,ast.FunctionDef) and j.name=='sole_cubic')
    exec(compile(ast.Module(body=[n],type_ignores=[]),str(exterior),'exec'),globals())
else:
    # Reuse exactly the existing mixed f0 / C bank, stopping before legacy unit tests.
    mixed=src[src.index('def check_mixed_final'):src.index('\ndef check_exterior_two_receiver')]
    mixed=mixed[:mixed.index('            noncyc=')].replace('    assert p==100279\n','')
    exec(mixed,bank)
    mixed_roles={}
    def take(r,s,S,T,G,W,PD,JP,t,U,f,common):
        assert common[0]
        def eliminate(h):
            lin=[0,0]
            for y in U:
                k=JP[t][y]*prod(z-h for z in U if z!=y)
                lin=add(lin,scale(f[y],k))
            return bank['binary_resultant'](common,lin,det)
        samples=tuple(range(7))
        P=add(*(scale(card(samples,h),eliminate(h)) for h in samples))
        assert len(P)==7 and P[-1] and ev(P,7)==eliminate(7),(r,s,t,P)
        mixed_roles.setdefault((r,s),[]).append(P)
    bank['check_mixed_final'](p,R,extra=take)

red=()
def mk(a,b,c):
    a%=p;b%=p;c%=p
    if b or c:return E(a,b,c)
    return a
def unpack(w):
    if type(w)==E:return w.v
    return (w,0,0)
class E:
    __slots__=('v',)
    def __init__(self,a,b,c=0):self.v=(a,b,c)
    def __bool__(self):return bool(self.v[0] or self.v[1] or self.v[2])
    def __eq__(self,w):
        a,b,c=unpack(w)
        return self.v==(a%p,b%p,c%p)
    def __hash__(self):return hash(self.v)
    def __mod__(self,m):
        assert m==p
        return self
    def __neg__(self):
        a,b,c=self.v
        return mk(-a,-b,-c)
    def __add__(self,w):
        a,b,c=self.v;u,v,w=unpack(w)
        return mk(a+u,b+v,c+w)
    __radd__=__add__
    def __sub__(self,w):
        a,b,c=self.v;u,v,w=unpack(w)
        return mk(a-u,b-v,c-w)
    def __rsub__(self,w):
        a,b,c=self.v;u,v,w=unpack(w)
        return mk(u-a,v-b,w-c)
    def __mul__(self,w):
        a,b,c=self.v;u,v,w=unpack(w)
        if not v and not w:return mk(a*u,b*u,c*u)
        if len(red)==2:
            m,n=red;Z=b*v
            return mk(a*u+Z*m,a*v+b*u+Z*n,0)
        m,n,l=red
        z3=b*w+c*v;z4=c*w
        z3+=l*z4
        return mk(a*u+m*z3,a*v+b*u+n*z3+m*z4,a*w+b*v+c*u+l*z3+n*z4)
    __rmul__=__mul__
    def inverse(self):
        a,b,c=self.v
        if len(red)==2:
            m,n=red
            den=pow((a*(a+b*n)-b*b*m)%p,-1,p)
            return mk((a+b*n)*den,-b*den,0)
        m,n,l=red
        d=c*m;e=a+c*n;f=b+c*l
        h=f*m;i=d+f*n;j=e+f*l
        x=e*j-i*f;y=i*c-b*j;z=b*f-e*c
        den=pow((a*x+d*y+h*z)%p,-1,p)
        return mk(x*den,y*den,z*den)
    def __pow__(self,k,mod=None):
        if k<0:return pow(self.inverse(),-k)
        a=self;b=1
        while k:
            if k&1:b=(b*a)%p
            a=a*a;k//=2
        return b
    def __repr__(self):return f'E{self.v}'

def aspoly(x):
    return list(x.v) if type(x)==G else [x%p]
def trim(a):
    while a and a[-1]==0:a.pop()
    return a
def rawmul(a,b):
    c=[0]*max(0,len(a)+len(b)-1)
    for i,v in enumerate(a):
        if v:
            for j,w in enumerate(b):c[i+j]+=v*w
    return trim([x%p for x in c])
def rawsub(a,b):
    c=[0]*max(len(a),len(b))
    for i,v in enumerate(a):c[i]+=v
    for i,v in enumerate(b):c[i]-=v
    return trim([x%p for x in c])
def divrem(a,b):
    a=a.copy();c=[0]*max(0,len(a)-len(b)+1);il=pow(b[-1],-1,p)
    while len(a)>=len(b):
        k=len(a)-len(b);t=a[-1]*il%p;c[k]=t
        for j,w in enumerate(b):a[j+k]=(a[j+k]-t*w)%p
        trim(a)
    return trim(c),a
def poly(a):
    a=trim([x%p for x in a]);n=len(red)
    if len(a)>n:
        for k in range(len(a)-1,n-1,-1):
            v=a[k]
            if v:
                for j,x in enumerate(red):a[k-n+j]=(a[k-n+j]+v*x)%p
        a=trim(a[:n])
    return G(tuple(a)) if len(a)>1 else (a[0] if a else 0)
gc={}
class G:
    __slots__=('v',)
    def __init__(self,v):self.v=v
    def __hash__(self):return hash(self.v)
    def __bool__(self):return bool(self.v)
    def __eq__(self,w):return self.v==tuple(trim(aspoly(w)))
    def __mod__(self,k):
        assert k==p
        return self
    def __repr__(self):return f'G{self.v}'
    def __neg__(self):return poly([-x for x in self.v])
    def __add__(self,w):return poly(rawsub(list(self.v),[-x for x in aspoly(w)]))
    __radd__=__add__
    def __sub__(self,w):return poly(rawsub(list(self.v),aspoly(w)))
    def __rsub__(self,w):return poly(rawsub(aspoly(w),list(self.v)))
    def __mul__(self,w):return poly(rawmul(list(self.v),aspoly(w)))
    __rmul__=__mul__
    def inv(self):
        if self.v in gc:return gc[self.v]
        a,b=[-x%p for x in red]+[1],list(self.v);m,n=[],[1]
        while b:
            q,r=divrem(a,b);a,b=b,r;m,n=n,rawsub(m,rawmul(q,n))
        assert len(a)==1
        z=pow(a[0],-1,p)
        w=poly([x*z%p for x in m])
        gc[self.v]=w
        return w
    def __pow__(self,k,mod=None):
        if k<0:return pow(self.inv(),-k)
        a=self;b=1
        while k:
            if k&1:b=b*a%p
            a=a*a%p;k//=2
        return b


x=sym.symbols('x')
typed=bank['early_typed_provider'](p,I,ev,card,det)
factors=total=0
degrees={}
counts=[0]*4
scalar=[0]*6

def guard(value,tag,*args):
    counts0=scalar[tag]
    scalar[tag]=counts0+1
    assert value%p,(mode,tag,args)

for r,s in permutations(R,2):
    reverse=[z for z in R if z not in (r,s)]
    V=[0,-r**3,6*r*r,-10*r,5]
    polys=( [sole_cubic(reverse,V,u,v,w) for u,v,w,t in permutations(reverse)]
            if mode=='sole' else mixed_roles[r,s] )
    seen=set()
    for C in polys:
        P=sym.Poly.from_list(C[::-1],x,modulus=p)
        assert P.degree()==(3 if mode=='sole' else 6)
        fac=P.monic().factor_list()[1]
        rebuilt=sym.Poly(1,x,modulus=p)
        for f,k in fac:
            assert f.is_monic and f.is_irreducible
            rebuilt*=f**k
            seen.add(tuple((-int(a))%p for a in f.all_coeffs()[1:][::-1]))
        assert rebuilt==P.monic()
        total+=1
    a,b=(1-s)%p,(1-r)%p
    for red in sorted(seen):
        factors+=1
        degrees[len(red)]=degrees.get(len(red),0)+1
        gc.clear()
        ext=(1-red[0])%p if len(red)==1 else (E(1,p-1,0) if len(red)<=3 else G((1,p-1)))
        S=[ext]+[t for t in R if t not in(a,b)]
        T=[*S,a]
        for t in [0,1,*R]:guard(ext-t,0,r,s,red,t)
        for t in T:guard(J(card([0,*T],t),a),1,r,s,red,t)
        for t,u in combinations(S,2):
            H=hull([0,a,t,u]);m=[J([0]*j+H,a) for j in range(3)]
            guard(m[0]*m[2]-m[1]**2,2,r,s,red,t,u)
        for t,u in permutations(T,2):guard(t-2*u,3,r,s,red,t,u)
        for t in T:
            for k in range(5):
                for U in combinations([y for y in T if y!=t],k):
                    nodes=[0,t,*U]
                    guard(J(hull(nodes),t),4,r,s,red,t,U)
                    for y in nodes:guard(J(card(nodes,y),t),5,r,s,red,t,y,U)

        c9,_=bank['check_unit_nine'](p,R,roles=[(a,b,S)])
        c10,_=bank['check_unit_ten'](p,R,roles=[(a,b,S)])
        tc,_,gc_count,_=typed(S)
        counts[0]+=sum(c9.values())
        counts[1]+=sum(c10.values())
        counts[2]+=sum(tc)
        counts[3]+=gc_count

assert (total,factors)==((720,244) if mode=='sole' else (120,336))
assert sorted(degrees.items())==([(1,158),(2,56),(3,30)] if mode=='sole'
                                  else [(1,132),(2,112),(3,44),(4,28),(6,20)])
assert scalar==([1952,1464,2440,7320,45384,200568] if mode=='sole'
                 else [2688,2016,3360,10080,62496,276192])
assert counts==([118584,191540,82960,58560] if mode=='sole'
                 else [163296,263760,114240,80640])
print('exterior old banks at exact parameter factors:',mode,p,total,factors,sorted(degrees.items()),flush=True)
print('clock/cardinal/Gram/half/hull/short-cardinal:',scalar,flush=True)
print('stage-nine/stage-ten/typed/two-geometric:',counts,flush=True)
