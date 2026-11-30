"""Independent Python-standard-library cubic and leaf-graft literal check."""
from fractions import Fraction as Q
from functools import lru_cache
from math import prod
from pathlib import Path
import gzip,json,hashlib

MOD=None
class F:
    __slots__=('q',)
    def __init__(self,v=0):
        if isinstance(v,F):self.q=v.q
        elif isinstance(v,(list,tuple)):self.q=tuple(map(Q,v));assert len(self.q)==3
        else:self.q=(Q(v),Q(0),Q(0))
    def __bool__(a):return any(a.q)
    def __eq__(a,b):return a.q==F(b).q
    def __add__(a,b):return F([x+y for x,y in zip(a.q,F(b).q,strict=True)])
    __radd__=__add__
    def __neg__(a):return F([-x for x in a.q])
    def __sub__(a,b):return a+-F(b)
    def __rsub__(a,b):return F(b)+-a
    def __mul__(a,b):
        v=[Q(0)]*5
        for i,x in enumerate(a.q):
            for j,y in enumerate(F(b).q):v[i+j]+=x*y
        for k in (4,3):
            for i,x in enumerate(MOD):v[k-3+i]-=v[k]*x
        return F(v[:3])
    __rmul__=__mul__
    def __pow__(a,n):
        if not n:return F(1)
        b=a**(n//2)
        return a*b*b if n%2 else b*b

@lru_cache(None)
def n(t):return 1+sum(map(n,t))
def graft(t):
    yield tuple(sorted(t+((),)))
    for i,w in enumerate(t):
        for u in graft(w):yield tuple(sorted(t[:i]+(u,)+t[i+1:]))
def cats(order):
    a=[()];T=[]
    for k in range(1,order+1):
        T+=a
        if k<order:a=sorted({u for t in a for u in graft(t)})
    return T
def dot(a,b):return sum(x*y for x,y in zip(a,b,strict=True))
def adj(A,v):return [sum(v[i]*A[i][j]for i in range(j+1,len(A)))for j in range(len(A))]
def shape(A,T):
    L={};P={}
    for t in T:
        L[t]=[prod(P[u][i]for u in t)for i in range(len(A))]
        P[t]=[n(t)*sum(v*L[t][i]for i,v in enumerate(r))for r in A]
    return L,P
def pe(P,x):
    v=0
    for u in reversed(P):v=v*x+u
    return v

def main():
    global MOD
    src=gzip.decompress(Path(__file__).with_name('literal.json.gz').read_bytes())
    v=json.loads(src);P=v['P']
    assert P==[8232,-39995,22136,32212]
    prime=next(q for q in (7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71)
                    if P[-1]%q and all(pe(P,i)%q for i in range(q)))
    assert prime>1
    MOD=[Q(u,P[-1])for u in P[:-1]]
    A=[list(map(F,row))for row in v['A']]
    p,c,h,th,S,Qr=(list(map(F,v[k]))for k in ('p','c','h','theta','carrier','carrier_poly'))
    assert len(A)==19 and all(len(row)==i for i,row in enumerate(A))
    assert [sum(row)for row in A]==c and A[10][9]
    assert c[9]==Q(3,20) and c[-1]==Q(19,20)
    assert all(p[i]for i in (0,6,7,8,*range(10,19)))
    assert not any(p[1:6]+[p[9]])
    e=Q(1,2);qe=Q(64,525)
    assert p[6:9]==[qe,-qe/3,qe/3] and c[6:9]==[e]*3
    hp=list(map(Q,[0,'1/66','-3/11','14/11',-2,1]))
    assert h[:9]==[0]*9 and h[9:]==[pe(hp,z)for z in c[9:]] and all(h[9:])
    assert all(dot(p,[x**j for x in c])==Q(1,(j+1)*(j+2))for j in range(11))
    assert all(not dot(p,[s*x**j for s,x in zip(h,c,strict=True)])for j in range(6))
    assert not dot(p,[s*s for s in h])
    T=cats(10);f,g=shape(A,T)
    low=[t for t in T if n(t)<=5]
    for t in low:
        w=n(t);eX=g[t][9]-c[9]**w
        bX=eX*Q(1,h[9].q[0]);assert h[9].q[1:]==(0,0)
        assert g[t][6]-Q(1,3)*g[t][7]+Q(1,3)*g[t][8]==e**w
        assert all(g[t][i]==c[i]**w+bX*h[i]for i in range(9,19))
        if w<=4:assert not bX
    assert any(g[t][9]!= c[9]**5 for t in low if n(t)==5)
    assert len([t for t in T if n(t)<=9])==486
    assert all(dot(p,f[t])==Q(1,n(t)*(n(t)+1))for t in T if n(t)<=9)
    flat=[t for t in cats(11)if all(n(u)<=5 for u in t)]
    assert len(flat)==572 and all(dot(p,[prod(g[u][i]for u in t)for i in range(19)])
                                                   ==Q(1,n(t)*(n(t)+1))for t in flat)
    assert all(not dot(S,f[t])for t in T if n(t)<=8)
    assert len(T)==1205 and all(not dot(th,f[t])for t in T) and not any(adj(A,th))
    t5=((),)*4
    assert dot(th,[x*x for x in g[t5]])
    t10=((),(),(),((),)*5)
    assert dot(p,f[t10])-Q(1,110)==F(v['defect']) and F(v['defect'])
    assert dot(S,[x**8 for x in c])==Qr[-1] and Qr[-1]
    assert dot(p,f[(((),)*8,)])-Q(1,110)==9*Qr[-1]
    print('Independent cubic replay (irreducible mod',prime,'): all 486 p9, 572 flats, 1205 Θ10, 200 S8.')
    print('All actual through-five primitive reads, literal H and H² moments, separate size-ten and Θ-eleven failures.')
    print('Raw literal SHA-256',hashlib.sha256(src).hexdigest())
if __name__=='__main__':main()
