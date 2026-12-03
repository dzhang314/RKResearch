"""Independent coefficient / moment / original matrix replay. No GCD or linear solver."""
from pathlib import Path
from math import comb,factorial
from itertools import permutations,product
import json,lzma
from flint import fmpq_poly as P,fmpq as Q

where=Path(__file__).resolve().parent
forms=json.loads((where.parent/'sdirk-eight-depth-eight-adjacent-singleton-rank-pencils'/'original.json').read_text())['forms']

def convolve(a,b):
    z=[0]*max(0,len(a)+len(b)-1)
    for i,s in enumerate(a):
        for j,t in enumerate(b):z[i+j]+=s*t
    return z

def bez(f,book):
    """Cross-multiplied equality over Z[X], with no quotient reduction."""
    outs={}
    for (du,u),(ds,s),(dt,t) in book:
        assert du>0 and ds>0 and dt>0
        left=convolve(u,s);right=convolve(f,t);A=du*ds
        for i in range(max(len(left),len(right),1)):
            assert dt*(left[i]if i<len(left)else 0)+A*(right[i]if i<len(right)else 0)==(dt*A if i==0 else 0)
        outs[str(P(u)/du)]=P(s)/ds
    assert len(outs)==len(book)
    return outs

def run(data):
    u=data['u'];f=data['G'];d=len(f)-1;mod=P(f)
    inverses=bez(f,data['bezout'])
    def bp(x):z,n=x;return P(n)/z
    h=list(map(bp,data['h']));assert h[-1]==1 and len(h)==(3 if d==3 else 2)
    m,l=[[bp(v)for v in s]for s in data['slices']]
    for saved,t in zip((m,l),(forms[0][0],forms[2][0])):
        for k in range(4):
            orig=P([sum(q*u**j for (a,j,b),q in t if a==i and b==k)for i in range(1+max(e[0]for e,q in t))])%mod
            assert orig==saved[k]
    def inv(x):
        r=inverses[str(x)];assert x*r%mod==1
        return r
    inv(m[-1]);inv(l[-1])
    raw=[(m[3]*l[i]-l[3]*m[i])%mod for i in range(3)]
    q=[t*inv(raw[-1])%mod for t in raw]
    if d==3:assert q==h
    else:
        a=[(m[i]-(m[3]*q[i-1]if i else 0))%mod for i in range(3)]
        r=[(a[i]-a[2]*q[i])%mod for i in range(2)]
        assert h[0]==r[0]*inv(r[1])%mod
    class E:
        def __init__(self,a=0,b=0):
            if isinstance(a,E):self.u,self.v=a.u,a.v
            else:
                self.u=(a if isinstance(a,P)else P([a]))%mod
                self.v=(b if isinstance(b,P)else P([b]))%mod
                if len(h)==2:self.u=(self.u-self.v*h[0])%mod;self.v=P([])
        def __add__(self,w):w=E(w);return E(self.u+w.u,self.v+w.v)
        __radd__=__add__
        def __neg__(self):return E(-self.u,-self.v)
        def __sub__(self,w):return self+(-E(w))
        def __rsub__(self,w):return E(w)+(-self)
        def __mul__(self,w):
            w=E(w);a,b,c=self.u*w.u,self.v*w.u+self.u*w.v,self.v*w.v
            return E(a-c*h[0],b-c*h[1])
        __rmul__=__mul__
        def __eq__(self,w):w=E(w);return self.u==w.u and self.v==w.v
        def __pow__(self,n):
            r=E(1)
            for _ in range(n):r*=self
            return r
    def parsed(x):return E(bp(x[0]),bp(x[1]))
    def vec(x):return [parsed(y)for y in x]
    def mat(x):return [vec(y)for y in x]
    def det(a):
        n=len(a);z=E()
        for p in permutations(range(n)):
            v=E((-1)**sum(p[i]>p[j]for i in range(n)for j in range(i+1,n)))
            for i in range(n):v*=a[i][p[i]]
            z+=v
        return z
    g=E(P([0,1]));y=E(0,1);one=E(1);zero=E()
    assert all(sum(E(z)*y**i for i,z in enumerate(v))==zero for v in (m,l))
    def head(t):return [2*g**2*t**2*(t-1),-2*g*t*(2*t-1)*(t-2),(t-1)**2*(t-2)]
    F,V=head(E(u)),head(y)
    def raised(n,f):
        res=[zero]*(len(f)+n)
        for i,s in enumerate(f):
            for j in range(n+1):res[i+j]+=comb(n,j)*(-g)**(n-j)*s*Q(factorial(i),factorial(i+j))
        return res
    def integrate(f,v):return sum(a*b*Q(factorial(i)*factorial(j),factorial(1+i+j))for i,a in enumerate(f)for j,b in enumerate(v))
    def xmark(f,t=0):return [a-t*b for a,b in zip([zero]+f,f+[zero])]
    def dot(a,b):return sum(x*y for x,y in zip(a,b))
    # Independent literal folded definitions of M,L; no integer table is used here.
    f1=raised(1,F);f2=raised(2,F);v1=raised(1,[one]);v2=xmark(v1,g*(1+y))
    sig=[raised(2,v1),raised(1,v2),xmark(v2,g*(1+2*y))]
    assert integrate(raised(3,F),V)==zero
    assert det([[integrate(f,s) for f in (f1,f2,xmark(f1))]for s in sig])==zero
    D=integrate(f2,V);c=vec(data['clocks']);w=mat(data['rows']);n=mat(data['delta']);r=mat(data['reciprocal'])
    assert c[0]==g*(2 if u==1 else 1) and c[3:]==[1-g*(1+2*y),1-g*(1+y),1-g]
    assert D*c[1]==integrate(raised(1,xmark(f1)),V) and D*c[2]==integrate(xmark(f2),V)
    # Closed binomial formula for repeated J-g on T^k times F. No interpolation solve.
    for j,row in enumerate(w):
        assert len(row)==j+1
        for k in range(j+1):
            rhs=sum(comb(5-j,t)*(-g)**(5-j-t)*a*Q(factorial(k+i),factorial(k+i+t+1))
                    for i,a in enumerate(F)for t in range(6-j))
            assert dot(row,[x**k for x in c])==rhs
    om=w[5]
    assert [len(row)for row in n]==[len(row)for row in r]==list(range(6))
    for j in range(1,6):
        for k in range(j):assert sum(w[j][i]*n[i][k]for i in range(k+1,j+1))==w[j-1][k]
    for i in range(6):
        for j in range(i):assert om[5-i]*r[i][j]==om[5-j]*n[5-j][5-i]
    x=[1-e for e in reversed(c)]
    assert all(sum(row)+g==site for row,site in zip(r,x))
    A=[[r[i][j]if j<i else g if j==i else zero for j in range(6)]for i in range(6)]
    R=[[(x[i]-x[j])*A[i][j]-sum(A[i][k]*A[k][j] for k in range(6))for j in range(6)]for i in range(6)]
    d2=[dot(a,x)-e**2*Q(1,2)for a,e in zip(A,x)]
    ns=[sum(row)for row in r]
    cols=[ [dot(row,v)for row in R]for v in ([one]*6,x,[e**2 for e in x],[dot(row,ns)for row in r]) ]
    a=list(map(list,zip(*cols)))
    V4=det(a[:4]);fit=vec(data['fit']);rhs=[v**2 for v in d2]
    assert all(dot(row,fit)==s for row,s in zip(a[:4],rhs))
    sq=[s-dot(row,fit) for row,s in zip(a[4:],rhs[4:])]
    for t in range(2):
        indices=[0,1,2,3,4+t]
        assert det([a[j]+[rhs[j]]for j in indices])==V4*sq[t]
    # The two nodal integrals independently use elementary symmetric sums.
    from itertools import combinations
    nd=[]
    for k in (0,1):
        z=zero
        for t in range(7):
            for sel in combinations(c,t):
                v=E(Q((-1)**t,7-t+k))
                for v0 in sel:v*=v0
                z+=v
        nd.append(z)
    units=[D]+[s-t for i,s in enumerate(c)for t in c[:i]]+[q[-1]for q in w]+om+sq+nd+[V4]
    assert len(units)==len(data['units'])==33
    for z,(s,i) in zip(units,data['units']):
        assert z==parsed(s) and z*parsed(i)==one
    # Contrast control: all 16 length-four linear A/C words, less their scalar profiles,
    # lie in the true R-column span here, so these linear tests alone do not separate.
    for ops in product((0,1),repeat=4):
        z=[one]*6;alpha=Q(1)
        for j,mark in enumerate(ops):
            if mark:z=[site*t for site,t in zip(x,z)]
            else:z=[dot(row,z)for row in A];alpha/=j+1
        v=[t-alpha*site**4 for t,site in zip(z,x)]
        cr=[det([k[:j]+[e]+k[j+1:] for k,e in zip(a[:4],v[:4])])for j in range(4)]
        assert all(dot(row,cr)==V4*e for row,e in zip(a,v))
    print('u',u,'d',d,':',len(inverses),'independent integer polynomial Bezout identities; 21 binomial moment equations, 15 strict taps, two augmented 5x5 determinants, two nodal integrals and 33 inverse products exact. All 16 linear fourth-word residuals vanish.')
def main():
    cases=json.loads(lzma.decompress((where/'witness.json.xz').read_bytes()))
    assert [(c['u'],len(c['G'])-1)for c in cases]==[(1,3),(1,12),(2,3),(2,12)]
    for c in cases:run(c)
    print('Four entire original fibre algebras; independent audit computed no new inverse or GCD, linear solve, primes or selected roots.')
if __name__=='__main__':main()
