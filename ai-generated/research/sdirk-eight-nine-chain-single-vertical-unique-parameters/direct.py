"""Rebuild all six sextics from genuine paid words and four minors by exact subset determinants."""
from functools import lru_cache
from itertools import combinations
from math import gcd
from pathlib import Path
import json


class P:
    """Sparse integer polynomials in the diagonal, other ratio, and fourth clock."""
    def __init__(self,c):
        if isinstance(c,int):c={(0,0,0):c}
        self.d={m:a for m,a in c.items()if a}
    def __eq__(self,o):return self.d==tag(o).d
    def __add__(self,o):
        d=self.d.copy()
        for m,a in tag(o).d.items():d[m]=d.get(m,0)+a
        return P(d)
    __radd__=__add__
    def __neg__(self):return P({m:-a for m,a in self.d.items()})
    def __sub__(self,o):return self+-tag(o)
    def __rsub__(self,o):return tag(o)+-self
    def __mul__(self,o):
        d={}
        for (i,j,k),a in self.d.items():
            for (p,q,r),b in tag(o).d.items():
                m=i+p,j+q,k+r;d[m]=d.get(m,0)+a*b
        return P(d)
    __rmul__=__mul__
    def __pow__(self,n):
        v=P(1)
        for _ in range(n):v*=self
        return v
    def divided(self,n):
        assert all(a%n==0 for a in self.d.values())
        return P({m:a//n for m,a in self.d.items()})
    def remove_g(self,k):
        assert all(i>=k for i,j,a in self.d)
        return P({(i-k,j,a):z for (i,j,a),z in self.d.items()})
    def slice_a(self,n):
        assert all(a<=1 for i,j,a in self.d)
        return P({(i,j,0):z for (i,j,a),z in self.d.items()if a==n})


def tag(o):return o if isinstance(o,P)else P(o)
G,V,A=(P({m:1})for m in [(1,0,0),(0,1,0),(0,0,1)])


def from_words(phase,raw):
    # Directions are in original chronology. The opposite regular mark is
    # C-(1-a)I, the negative of the mark in its reflected local coordinate.
    t=phase*G;u=V*G
    param={'N':G,'z':P(0),'f0':G,'f1':G+t,'f2':G+2*t,'r':1-G-u,'c':1-A}
    @lru_cache(None)
    def read(w,n):
        if not w:
            assert 40320%n==0
            return P(40320//n)
        s=w[0];v=w[1:]
        next_entry=read(v,n+1)
        return (next_entry.divided(n)if s=='N'else next_entry)-param[s]*read(v,n)
    def coeff(z):
        return G**2*(3*z-2*G),4*z*G**2-(G**2+2*G*z-z**2)*(2*G-z)
    p,q=coeff(t);r,s=coeff(u)
    first=[[(p,('N','f1','N')),(-q,('N','N','N'))],[(P(1),('f0','f1','f2'))]]
    last=[[(-r,('N','r','N')),(-s,('N','N','N'))],
          [(-r,('c','r','N')),(-s,('c','N','N'))]]
    def mat(w):
        return [[sum((c*d*read(v+w+z,1)for c,v in first[j]for d,z in last[i]),P(0))
                 for j in range(2)]for i in range(2)]
    b,k,t=mat(()),mat(('z',)),mat(('N',))
    def det(m):return m[0][0]*m[1][1]-m[0][1]*m[1][0]
    def polar(m,t):return m[0][0]*t[1][1]+t[0][0]*m[1][1]-m[0][1]*t[1][0]-t[0][1]*m[1][0]
    # The three physical determinants have the same full factor -g^9/8
    # compared with the normalized opposite-coordinate pencil.
    e=[(-8*z).remove_g(9)for z in [det(t),polar(b,t),polar(k,t)]]
    lines=[(f.slice_a(1),f.slice_a(0))for f in e]
    common=raw['scalar']*G**(2*phase+2)*V**3*(V-1)**2*(V-2)
    for idx,(i,j)in enumerate(combinations(range(3),2)):
        target=P({(k,n,0):c for n,p in enumerate(raw['sextics'][idx])for k,c in enumerate(p)})
        assert lines[i][0]*lines[j][1]-lines[j][0]*lines[i][1]==common*target
    print('phase',phase,': all three common-point polynomials agree coefficientwise with full actual signed/ordinary words')


def evaluate(p,x):
    v=0
    for a in reversed(p):v=v*x+a
    return v


def subset_det(a):
    n=len(a);allbits=(1<<n)-1;table=[0]*(allbits+1);table[0]=1
    for mask in range(allbits):
        v=table[mask]
        if not v:continue
        j=mask.bit_count();un=allbits^mask
        while un:
            bit=un&-un;un^=bit;i=bit.bit_length()-1
            term=v*a[j][i]
            table[mask|bit]+=(-term if (mask>>(i+1)).bit_count()%2 else term)
    return table[-1]


def poly_mod_gcd(a,b,p):
    def trim(x):
        while x and not x[-1]:x.pop()
        return x
    a=trim([x%p for x in a]);b=trim([x%p for x in b])
    while b:
        inv=pow(b[-1],-1,p)
        while len(a)>=len(b):
            n=len(a)-len(b);c=a[-1]*inv%p
            for j,t in enumerate(b):a[n+j]=(a[n+j]-c*t)%p
            trim(a)
        a,b=b,a
    inv=pow(a[-1],-1,p)
    return [z*inv%p for z in a]


def reconstruct(raw):
    x=raw['x'];C=raw['sextics'];empty=[]
    rows=[[empty]*j+h+[empty]*(3-j)for h in C for j in range(4)]
    stripped=[];vals=[]
    for data in raw['minors']:
        I,J=data['rows'],data['columns'];p=data['primitive'];scale=data['content']
        assert len(I)==len(set(I))==len(J)==len(set(J))==9 and scale and gcd(*p)==1 and p[-1]>0
        a=[[rows[i][j]for j in J]for i in I]
        # Every product in the determinant uses one entry from each row.
        bound=sum(max(len(z)-1 for z in q)for q in a);assert len(p)-1<=bound
        for t in range(bound+1):
            mat=[[evaluate(z,t)for z in q]for q in a]
            assert subset_det(mat)==scale*evaluate(p,t)
        order=next(i for i,c in enumerate(p)if c)
        assert order==data['valuation'];vals.append(order);stripped.append(p[order:])
        print('phase',x,'9x9 minor degree',len(p)-1,'checked at',bound+1,'integer arguments (full degree bound)', 'g-order',order)
    for prime in [101,1009]:
        assert all(prime%i for i in range(2,int(prime**.5)+1))
        assert all(p[-1]%prime for p in stripped)
        assert poly_mod_gcd(*stripped,prime)==[1]
    print('phase',x,': full-degree reductions mod 101 and 1009 are coprime after separate diagonal powers; shared power',min(vals))


if __name__=='__main__':
    data=json.loads((Path(__file__).resolve().parent/'minors.json').read_text())
    assert [r['x']for r in data]==[1,2]
    for raw in data:
        from_words(raw['x'],raw)
        reconstruct(raw)
