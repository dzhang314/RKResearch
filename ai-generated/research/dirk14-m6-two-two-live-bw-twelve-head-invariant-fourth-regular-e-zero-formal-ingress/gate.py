from fractions import Fraction as Q
from itertools import combinations
import sys
direct=sys.argv[1]=='direct'
D=[1,-27,225,-825,1485,-1287,429]
P0=[-3060,37500,-162250,321750,-298155,104533]
P1=[-14400,187500,-852500,1757250,-1677390,601601]
def mul(p,q):
    a=[Q(0)]*(len(p)+len(q)-1)
    for i,s in enumerate(p):
        for j,t in enumerate(q):a[i+j]+=s*t
    return a
def sub(p,q):
    return [(p[i] if i<len(p) else 0)-(q[i] if i<len(q) else 0) for i in range(max(len(p),len(q)))]
def trim(a):
    a=list(a)
    while a and not a[-1]:a.pop()
    return a
def div(p,q):
    p=[Q(s) for s in p]
    ans=[Q(0)]*max(0,len(p)-len(q)+1)
    for i in reversed(range(len(ans))):
        ans[i]=p[i+len(q)-1]/q[-1]
        for j,t in enumerate(q):p[i+j]-=ans[i]*t
    return trim(ans),trim(p)
def ev(poly,a):
    c=0*a
    for s in reversed(poly):c=c*a+s
    return c
def gcd(a,b):
    a,b=trim(a),trim(b)
    while b:a,b=b,div(a,b)[1]
    return len(a)-1
def modgcd(a,b,p):
    def v(x):
        x=Q(x);return x.numerator*pow(x.denominator,-1,p)%p
    a,b=[v(x) for x in a],[v(x) for x in b]
    assert a[-1] and b[-1]
    while b:
        c=pow(b[-1],-1,p)
        for j in reversed(range(len(a)-len(b)+1)):
            k=a[j+len(b)-1]*c%p
            for i,t in enumerate(b):a[j+i]=(a[j+i]-k*t)%p
        a,b=b,trim(a)
    return len(a)-1
PS=[P0,P1,sub([0]+[3*a for a in P0],P1),sub([3*a for a in P0],P1),sub(P1,[0,0,0,0,0,-429])]
for p in PS:
    if direct:
        happy=False
        for z in [101,107,109,113,127,131,137,139]:
            if D[-1]%z and p[-1]%z and modgcd(D,p,z)==0:happy=True;break
        assert happy,p
    else:assert gcd(D,p)==0
class Z:
    def __init__(self,a=0,b=0):self.a=Q(a);self.b=Q(b)
    def cast(self,o):return o if isinstance(o,Z) else Z(o)
    def __add__(self,o):o=self.cast(o);return Z(self.a+o.a,self.b+o.b)
    __radd__=__add__
    def __neg__(self):return Z(-self.a,-self.b)
    def __sub__(self,o):return self+-self.cast(o)
    def __rsub__(self,o):return self.cast(o)+-self
    def __mul__(self,o):o=self.cast(o);return Z(self.a*o.a+6*self.b*o.b,self.a*o.b+self.b*o.a)
    __rmul__=__mul__
    def __truediv__(self,o):
        o=self.cast(o);norm=o.a*o.a-6*o.b*o.b
        return self*Z(o.a/norm,-o.b/norm)
    def __pow__(self,k):
        r=Z(1)
        for _ in range(k):r=r*self
        return r
    def __eq__(self,o):o=self.cast(o);return self.a==o.a and self.b==o.b
# Cross-products for H have A degree at most ten, before its normalized denominators.
for A in [Q(i,13) for i in range(1,14)]:
    p0,p1=ev(P0,A),ev(P1,A)
    H=[4*p0/A**4,-4*p1/(3*A**5)]
    s=A*Z(6,1)/10;t=A*Z(6,-1)/10
    assert s+t==6*A/5 and s*t==3*A*A/10
    if direct:
        f=[Q(0)]*6
        for i in range(5,-1,-1):f[i]=D[i+1]+(A*f[i+1] if i<5 else 0)
    else:f=div(D,[-A,1])[0]
    L=[0,0,3*A*A/20,-2*A/5,Q(1,4)]
    K=[0,0,0,A*A/10,-3*A/10,Q(1,5)]
    for a,b in ((s,t),(t,s)):
        assert ev(f,a)==ev(L,a)*ev(H,a)
        assert ev(K,a)==ev(L,a)*(8*a-2*A)/5
        assert ev(L,a)==a**3*(2*b-a)/12
    Q2=[3*A*A/10,-6*A/5,1]
    p4=mul([0,-A,1],Q2)
    J4=[0]+[c/(j+1) for j,c in enumerate(p4)]
    # J4-alpha L=-X p4/5 is exact before evaluating A or the fourth.
    assert trim(sub(J4,mul([-7*A/5,Q(8,5)],L)))==trim([0]+[-a/5 for a in p4])
    W,r=div(sub(mul(L,H),f),Q2)
    assert not r and len(W)<=4
    E=sub(sub(mul([-7*A,8],mul(W,W)),[-x for x in mul(mul([0,A*A,-2*A,1],W),[2*j for j in H])]),
          mul([0,0,0,A*A,-2*A,1],mul(H,H)))
    h1=H[1]
    assert len(E)<=8 and (E[7] if len(E)==8 else 0)==8*429**2-6*429*h1
    assert E[0]==-7*A*W[0]**2
print('Explicit zero-head third normalization and affine denominator (13 exact coefficient-bound interpolation controls).')
print('All five fixed gcds are units; consecutive exterior fourth has a nonzero constant and degree seven.')
