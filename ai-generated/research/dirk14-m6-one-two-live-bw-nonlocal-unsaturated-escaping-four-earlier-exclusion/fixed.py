"""Fixed Lobatto data; independent rational/Vandermonde or modular/cardinal paths."""
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt,prod

PRIMES=(1237,1361,202751,202987)
D=(1,-27,225,-825,1485,-1287,429)

class Fixed:
    def __init__(self,p,direct):
        self.p,self.direct=p,direct
        assert p>17 and 429%p and all(p%j for j in range(2,isqrt(p)+1))
        self.roots=tuple(t for t in range(p) if self.ev(D,t)==0)
        assert len(self.roots)==6 and not ({0,1}&set(self.roots))
        assert [429*a%p for a in self.hull(self.roots)]==[v%p for v in D]
        n=(0,*self.roots,1)
        if direct:
            values=self.solve([[pow(t,j,p) for t in n] for j in range(8)],
                              [self.inv(j+1) for j in range(8)])
            self.beta=dict(zip(n,values))
        else:
            self.beta={t:self.ip_at(self.card(n,t),1) for t in n}
        assert all(self.beta.values())
        assert all(sum(self.beta[t]*pow(t,j,p) for t in n)%p==self.inv(j+1) for j in range(14))
    def inv(self,x):
        return pow(int(x)%self.p,-1,self.p)
    def norm(self,a):
        a=[int(x)%self.p for x in a]
        while a and not a[-1]:a.pop()
        return a
    def ev(self,a,t):
        y=0
        for x in reversed(a):y=(y*t+x)%self.p
        return y
    def add(self,a,b):
        n=max(len(a),len(b)); out=[0]*n
        for i,x in enumerate(a):out[i]+=x
        for i,x in enumerate(b):out[i]+=x
        return self.norm(out)
    def scale(self,a,c):return self.norm([c*x for x in a])
    def sub(self,a,b):return self.add(a,self.scale(b,-1))
    def mul(self,a,b):
        if not a or not b:return []
        out=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):out[i+j]+=x*y
        return self.norm(out)
    def hull(self,ts):
        if self.direct:
            return [(-1)**(len(ts)-j)*sum(prod(s) for s in combinations(ts,len(ts)-j))
                    for j in range(len(ts)+1)]
        a=[1]
        for t in ts:a=self.mul(a,[-t,1])
        return a
    def card(self,ts,t):
        others=tuple(z for z in ts if z!=t)
        return self.scale(self.hull(others),self.inv(prod(t-z for z in others)))
    def ip(self,a):
        return self.norm([0]+[v*self.inv(i+1) for i,v in enumerate(a)])
    def ip_at(self,a,t):
        if self.direct:
            f=sum((Q(v*t**(j+1),j+1) for j,v in enumerate(a)),Q(0))
            return f.numerator*self.inv(f.denominator)%self.p
        return self.ev(self.ip(a),t)
    def solve(self,a,b):
        m=[self.norm(row+[v])+[] for row,v in zip(a,b)]
        n=len(m)
        m=[row+[0]*(n+1-len(row)) for row in m]
        for i in range(n):
            r=next(j for j in range(i,n) if m[j][i])
            m[i],m[r]=m[r],m[i]
            q=self.inv(m[i][i])
            m[i]=[x*q%self.p for x in m[i]]
            for j in range(n):
                if i!=j:m[j]=[(x-m[j][i]*y)%self.p for x,y in zip(m[j],m[i])]
        return [row[-1] for row in m]
    def interp(self,ts,values):
        if self.direct:
            return self.norm(self.solve([[pow(t,j,self.p) for j in range(len(ts))] for t in ts],values))
        out=[]
        for t,v in zip(ts,values):out=self.add(out,self.scale(self.card(ts,t),v))
        return out
    def context(self,sigma):
        ts=tuple(t for t in self.roots if t!=sigma)
        P=self.hull(ts)
        XP=[0]+P
        OP=[P[0]]+[P[j]-P[j-1] for j in range(1,len(P))]+[-P[-1]]
        T={t:self.ip_at(XP,t) for t in self.roots}
        S={t:(self.ip_at(OP,1)-self.ip_at(OP,t))%self.p for t in ts}
        assert all(T.values()) and all(S.values()) and self.ev(P,sigma)
        if self.direct:
            Dp={t:prod(t-z for z in ts if z!=t)%self.p for t in ts}
        else:
            deriv=[j*P[j] for j in range(1,len(P))]
            Dp={t:self.ev(deriv,t) for t in ts}
        F=self.interp(ts,[-self.beta[t]*Dp[t]*T[t]*S[t]%self.p for t in ts])
        assert len(F)==5 and all(self.ev(F,t) for t in ts)
        return ts,P,T,S,F
    def rem(self,a,b):
        a=self.norm(a)
        invb=self.inv(b[-1])
        while len(a)>=len(b):
            a=self.sub(a,[0]*(len(a)-len(b))+self.scale(b,a[-1]*invb))
        return a
    def gcd(self,a,b):
        while b:a,b=b,self.rem(a,b)
        return self.scale(a,self.inv(a[-1])) if a else []
    def rank(self,rows):
        a=[[v%self.p for v in row] for row in rows]
        r=0
        for j in range(len(a[0])):
            k=next((k for k in range(r,len(a)) if a[k][j]),None)
            if k is None:continue
            a[k],a[r]=a[r],a[k]
            z=self.inv(a[r][j])
            a[r]=[x*z%self.p for x in a[r]]
            for k in range(r+1,len(a)):
                q=a[k][j];a[k]=[(x-q*y)%self.p for x,y in zip(a[k],a[r])]
            r+=1
        return r
