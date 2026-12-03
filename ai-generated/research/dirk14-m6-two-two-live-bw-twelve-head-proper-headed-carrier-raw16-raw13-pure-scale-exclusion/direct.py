"""Independent stdlib finite certificate with a division-free determinant in the whole D quotient."""
from common import P,D,FACTORS,f25,profile,report

def trim(a):
    a=list(a)
    while a and not a[-1]:
        a.pop()
    return a

def padd(a,b):
    z=[0]*max(len(a),len(b))
    for i,c in enumerate(a):
        z[i]+=c
    for i,c in enumerate(b):
        z[i]+=c
    return trim(z)

def scale(a,c):
    return trim([v*c for v in a]) if c else []

def psub(a,b):
    return padd(a,scale(b,-1))

def pmul(a,b):
    if not a or not b:
        return []
    n=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                n[i+j]+=x*y
    return trim(n)

def fp(p):
    return trim([c%P for c in p])

def fpdiv(a,b):
    assert b
    a=fp(a)
    b=fp(b)
    q=[0]*max(0,len(a)-len(b)+1)
    h=pow(b[-1],-1,P)
    while len(a)>=len(b):
        d=len(a)-len(b)
        c=a[-1]*h%P
        q[d]=c
        for j,x in enumerate(b):
            a[d+j]=(a[d+j]-x*c)%P
        a=trim(a)
    return trim(q),a

def fpgcd(a,b):
    while b:
        a,b=b,fpdiv(a,b)[1]
    return fp(scale(a,pow(a[-1],-1,P))) if a else []

def fpinv(a,m):
    s,t=[1],[]
    b=m
    while b:
        q,r=fpdiv(a,b)
        a,b,s,t=b,r,t,fp(psub(s,pmul(q,t)))
    assert len(a)==1
    return fpdiv(scale(s,pow(a[0],-1,P)),m)[1]

def ppow(a,k,m):
    r=[1]
    while k:
        if k&1:
            r=fpdiv(pmul(r,a),m)[1]
        k//=2
        a=fpdiv(pmul(a,a),m)[1]
    return r

class Field:
    def __init__(self,m,a=0):
        self.m=m
        self.a=tuple(fpdiv(list(a) if isinstance(a,(list,tuple)) else [a],m)[1])
    def e(self,a):
        if isinstance(a,Field):
            assert a.m==self.m
            return a
        return Field(self.m,a)
    def __bool__(self):
        return bool(self.a)
    def __neg__(self):
        return Field(self.m,scale(self.a,-1))
    def __add__(self,a):
        return Field(self.m,padd(self.a,self.e(a).a))
    __radd__=__add__
    def __sub__(self,a):
        return self+-a
    def __rsub__(self,a):
        return -self+a
    def __mul__(self,a):
        if isinstance(a,int):
            return Field(self.m,scale(self.a,a))
        return Field(self.m,pmul(self.a,self.e(a).a))
    __rmul__=__mul__
    def __truediv__(self,a):
        a=self.e(a)
        assert a
        z=fpinv(list(a.a),self.m)
        assert fpdiv(pmul(z,a.a),self.m)[1]==[1]
        return self*Field(self.m,z)
    def __rtruediv__(self,a):
        return self.e(a)/self
    def __pow__(self,n):
        assert n>=0
        return Field(self.m,ppow(list(self.a),n,self.m))

def rem(a,b):
    a=list(a)
    assert b
    while len(a)>=len(b):
        i=len(a)-len(b)
        h=a[-1]/b[-1]
        for j,v in enumerate(b):
            a[i+j]-=v*h
        a=trim(a)
    return a

def gcd(a,b):
    while b:
        a,b=b,rem(a,b)
    return a

def main():
    assert not any(P%j==0 for j in range(2,11))
    assert 429%P
    f=fp(f25())
    g,h=(list(a) for a in FACTORS)
    assert len(f)==26 and fp(scale(pmul(g,h),f[-1]))==f
    for m in (g,h):
        n=len(m)-1
        # Independent Rabin certificates (prime degree divisor 2 or 17).
        a=[0,1]
        for i in range(1,n+1):
            a=ppow(a,P,m)
            if i==(4 if n==8 else 1):
                assert fpgcd(m,fp(psub(a,[0,1])))==[1]
        assert a==[0,1]
        x=Field(m,[0,1])
        nodes,amp=profile(x)
        assert all(nodes) and all(amp)
        assert all(v-w for i,v in enumerate(nodes) for w in nodes[:i])
        Da=[x.e(c)/D[-1] for c in D]
        assert len(gcd(Da,[i*Da[i] for i in range(1,7)]))==1

        def product(a,b):
            return rem(pmul(a,b),Da)

        # Independently construct the t-coefficients as polynomial divided differences in a.
        sample=[]
        for z,b in zip(nodes,amp):
            sample.append([scale([x.e(c) for c in D[k+1:]],z**k/b) for k in range(6)])
        def col(i,j,k):
            a,b,c=nodes[i],nodes[j],nodes[k]
            return [padd(psub(scale(A,b-a),scale(B,c-a)),scale(C,c-b))
                    for A,B,C in zip(sample[k],sample[j],sample[i])]

        # Ten-by-ten fixed-degree padded Sylvester. Each subset transition
        # is polynomial multiplication in K[a]/(D), never a pivot division.
        q,r=col(0,1,2),col(0,1,3)
        S=[([[]]*i)+list(reversed(l))+([[]]*(4-i)) for l in (q,r) for i in range(5)]
        dp={0:[x.e(1)]}
        for row in S:
            nxt={}
            for seen,v in dp.items():
                for j,w in enumerate(row):
                    if w and not (seen>>j)&1:
                        s=seen|(1<<j)
                        neg=(seen>>(j+1)).bit_count()%2
                        nxt[s]=padd(nxt.get(s,[]),scale(product(v,w),-1 if neg else 1))
            dp=nxt
        res=dp.get((1<<10)-1,[])
        assert len(gcd(res,Da))==1

        for j in (0,2,3):
            u=[0,1/nodes[j]]
            others=[i for i in range(4) if i!=j]
            v=[]
            for r in reversed(col(*others)):
                v=padd(product(v,u),r)
            assert len(gcd(v,Da))==1
    report()

if __name__=="__main__":
    main()
