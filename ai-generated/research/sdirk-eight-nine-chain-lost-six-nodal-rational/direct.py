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
def perm_det(a):
    z=P()
    for p in permutations(range(len(a))):
        v=P((-1)**sum(p[i]>p[j]for i in range(len(p))for j in range(i+1,len(p))))
        for i,j in enumerate(p):v*=a[i][j]
        z+=v
    return z
def field_factor(txt,key):
    return ast.literal_eval(re.search(r'^def '+key+r' : ZP := (\[.*?\])$',txt,re.M)[1])
for C in data:
    u=C['u'];a=(3-u)*g;t=g*u;v=g*Y;h=head(t);other=head(v)
    f=(src/f'SDIRK8ShortPencilData{u}.lean').read_text()
    for k,label in [('f3','Three'),('f12','Twelve')]:
        assert C[k]==field_factor(f,f'pencil{label}{u}')
    assert 161280*dot(N(N(N(h))),other)==g**6*seq(C['m'])
    D=dot(N(N(h)),other);M=dot(N(N(N(h))),other)
    s0=dot(N(N(X*h)),other);s1=dot(N(X*N(h)),other);s2=dot(X*N(N(h)),other)
    assert s2-2*s1+s0==0 and s0==(3-u)*(M+g*D)
    assert bool(D.t) # not the physical noncancellation proof
    nodes=[a,a+d,a+2*d,1-g-2*v,1-g-v,1-g]
    hull=P(1)
    for x in nodes:hull*=X-x
    q=[list(map(seq,row))for row in C['q']]
    for i in range(2):assert 840*integ(hull,i)==sum(x*d**j for j,x in enumerate(q[i]))
    # Full padded Sylvester determinant of the two quadratics in d.
    a0,a1,a2=q[0];b0,b1,b2=q[1]
    arr=[[a0,0,b0,0],[a1,a0,b1,b0],[a2,a1,b2,b1],[0,a2,0,b2]]
    det=perm_det(arr)
    assert C['content']==112 and det==112*seq(C['r'])
    # Check every original coefficient, even those above the nominal degree after specialization.
    t=seq([C['target']])
    assert seq(C['m'])*seq(C['U'])+seq(C['r'])*seq(C['V'])==t
    p,v,V=C['bezout']
    assert V>0 and seq([p])*t+seq([v])*seq([C['f3']])*seq([C['f12']])==V
    print('shift',u,': original balanced integral M; three true marked stamps and both clock identities exact in Q[g,Y].')
    print('Two original six-root integrals and all 24 signed determinant permutations, 11 polynomial rows, and integer nonzero target checked.')
print('Both loss shifts impossible for an ordinary lost head accompanied by pointwise b D2=0. No assertion of general head nonloss.')
print('Decompressed certificate SHA256:',hashlib.sha256(raw).hexdigest())
