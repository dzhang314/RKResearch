"""Independent sparse integer verification; no resultant routine, field division, or generator imports."""
from pathlib import Path
from fractions import Fraction as F
from itertools import permutations
from math import factorial
import json,lzma,re,ast,hashlib
r=Path(__file__).resolve().parent;src=r.parents[1]/'lean/RKCert/ReviewedNative'
raw=lzma.decompress((r/'witness.json.xz').read_bytes());data=json.loads(raw)
# Terms in (g,Y,d,X); all four variables independent, coefficients rational.
class P:
    def __init__(self,t=0):
        if isinstance(t,P):self.t=t.t
        elif isinstance(t,dict):self.t={k:v for k,v in t.items()if v}
        else:self.t={(0,0,0,0):t}if t else {}
    def __add__(self,t):
        z=dict(self.t)
        for k,v in P(t).t.items():z[k]=z.get(k,0)+v
        return P(z)
    __radd__=__add__
    def __neg__(self):return P({k:-v for k,v in self.t.items()})
    def __sub__(self,t):return self+-P(t)
    def __rsub__(self,t):return P(t)+-self
    def __mul__(self,t):
        z={}
        for k,v in self.t.items():
            for a,b in P(t).t.items():
                e=tuple(x+y for x,y in zip(a,k));z[e]=z.get(e,0)+v*b
        return P(z)
    __rmul__=__mul__
    def __pow__(self,n):
        assert isinstance(n,int)and n>=0
        q=P(1)
        for _ in range(n):q=q*self
        return q
    def __eq__(self,t):return self.t==P(t).t
    def extract(self,i,n):
        return P({k[:i]+(0,)+k[i+1:]:v for k,v in self.t.items()if k[i]==n})
g,Y,d,X=[P({tuple(int(i==j)for i in range(4)):1})for j in range(4)]
def seq(v):return P({(i,j,0,0):z for j,row in enumerate(v)for i,z in enumerate(row)})
def integ(v,n=0):
    q=P()
    for k,z in v.t.items():q+=P({k[:3]+(0,):F(z,k[3]+n+1)})
    return q
def J(v):return P({k[:3]+(k[3]+1,):F(z,k[3]+1)for k,z in v.t.items()})
def N(v):return J(v)-g*v
def head(t):
    p=N(P(1));return g**2*(3*t-2*g)*(X-g-t)*p-(4*t*g**2-(g**2+2*g*t-t**2)*(2*g-t))*N(p)
def dot(v,w):
    q=P()
    for i in range(1+max(k[3]for k in v.t)):
        a=v.extract(3,i)
        for j in range(1+max(k[3]for k in w.t)):
            q+=a*w.extract(3,j)*F(factorial(i)*factorial(j),factorial(1+i+j))
    return q
def field_factor(txt,key):
    return ast.literal_eval(re.search(r'^def '+key+r' : ZP := (\[.*?\])$',txt,re.M)[1])
for C in data:
    u=C['x'];t=g*u;v=g*Y;a=(3-u)*g
    p=head(t);q=head(v);s0=dot(N(N(X*p)),q);s1=dot(N(X*N(p)),q);s2=dot(X*N(N(p)),q)
    d=dot(N(N(p)),q);m=dot(N(N(N(p))),q)
    assert s0==(3-u)*(g*d+m) and s2+s0==2*s1
    D=seq(C['d']);S=seq(C['s'])
    assert 161280*d==g**6*D and 161280*s1==g**6*S and 161280*m==g**6*seq(C['m'])
    # Independently compare the original integer pair already linked to true clock reads.
    native=(src/f'SDIRK8ShortFaceData{u}.lean').read_text()
    chart=native.split(f'def p{u}S : Chart')[1].split('\ndef ')[0]
    d0={(int(i),int(j)):ast.literal_eval(k)for i,j,k in re.findall(r'\| (\d+),(\d+)=>(\[.*?\])',chart)}
    for i,l in enumerate(('d','s')):assert C[l]==[d0[i,j]for j in range(4)]
    assert C['f3']==field_factor((src/f'SDIRK8ShortPencilData{u}.lean').read_text(),f'pencilThree{u}')
    assert C['f12']==field_factor((src/f'SDIRK8ShortPencilData{u}.lean').read_text(),f'pencilTwelve{u}')
    # Form the original seven nodal factors before integrating; two are homogeneous in the common D.
    A=P(1)
    for z in [g+j*t for j in range(4)]+[1-g-2*v]:A*=X-z
    for k in range(3):assert 840*integ(A,k)==seq(C['p'][k])
    B=A*(D*X-S)*(D*X-(2*S-a*D));beta=1+2*Y-Y*Y
    assert C['content']>0 and 840*beta*integ(B)==C['content']*seq(C['z'])
    T=seq([C['target']]);k0,k1,k=C['bez']
    assert seq(C['m'])*seq(C['U'])+seq(C['z'])*seq(C['V'])==T
    assert seq([k0])*T+seq([k1])*seq([C['f3']])*seq([C['f12']])==k and k>0
    print('phase',u,': literal balanced heads, D, M and three marked clocks; both canonical integer clock rows reproduced.')
    print('True seven monic/homogeneous factors directly multiplied and integrated; all original mixed coefficients and positive Bezout scalar checked.')
print('Two exact unlocalized exits. No univariate elimination routine or finite-field step.')
print('Decompressed SHA256:',hashlib.sha256(raw).hexdigest())
