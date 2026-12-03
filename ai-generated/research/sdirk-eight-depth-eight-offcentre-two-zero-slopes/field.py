"""Small original number field and its monic degree-at-most-two extension algebra."""
from flint import fmpq_poly as Q,fmpq

class Field:
    def __init__(self,coeff):
        q=Q(coeff);self.mod=q/q.leading_coefficient()
    def mul(self,a,b):return (a*b)%self.mod
    def inv(self,a):
        d,s,_=a.xgcd(self.mod)
        assert d.degree()==0
        return s/d[0]
    @staticmethod
    def trim(v):
        while v and not v[-1]:v.pop()
        return v
    def monic(self,p):
        if not p:return []
        z=self.inv(p[-1]);return [self.mul(v,z) for v in p]
    def rem(self,p,q):
        assert q and q[-1]==1
        r=p.copy()
        while len(r)>=len(q):
            a=r.pop();j=len(r)-len(q)+1
            if a:
                for i,c in enumerate(q[:-1]):r[i+j]-=self.mul(a,c)
            self.trim(r)
        return r
    def gcd(self,p,q):
        while q:
            q=self.monic(q);p,q=q,self.rem(p,q)
        return self.monic(p)
    def source(self,table):
        d={tuple(m):a for m,a in table}
        m=max(j for i,j in d);n=max(i for i,j in d)
        return self.trim([Q([d.get((i,j),0)for i in range(n+1)])%self.mod for j in range(m+1)])

class Ring:
    def __init__(self,k,h):self.k,self.h=k,h
    def reduce(self,p):return self.k.rem(self.k.trim(p),self.h)
    def add(self,a,b):
        z=[Q(0)]*max(len(a),len(b))
        for i,v in enumerate(a):z[i]+=v
        for i,v in enumerate(b):z[i]+=v
        return self.k.trim(z)
    def neg(self,a):return [-v for v in a]
    def mul(self,a,b):
        if not a or not b:return []
        z=[Q(0)]*(len(a)+len(b)-1)
        for i,v in enumerate(a):
            for j,w in enumerate(b):z[i+j]+=self.k.mul(v,w)
        return self.reduce(z)
    def sub(self,a,b):return self.add(a,self.neg(b))
    def det(self,a):
        out=[]
        for i in range(3):
            j,k=(i+1)%3,(i+2)%3
            z=self.sub(self.mul(a[1][j],a[2][k]),self.mul(a[1][k],a[2][j]))
            out=self.add(out,self.mul(a[0][i],z))
        return out
    def inv(self,a):
        assert a
        if len(a)==1:return [self.k.inv(a[0])]
        assert len(self.h)==3 and len(a)==2
        b,c=a;v,w,_=self.h
        opp=[b-self.k.mul(c,w),-c]
        z=self.mul(a,opp);assert len(z)==1
        return self.mul(opp,[self.k.inv(z[0])])
    def ycoeff(self,table):
        return [self.reduce(self.k.source([[[i,j],v]for (i,j,t),v in table if t==u]))for u in range(4)]
    def eval(self,p,y):
        r=[]
        for z in reversed(p):r=self.add(z,self.mul(r,y))
        return r
    def sublin(self,f,j):
        r=[f+[[]],[[]]+f,j+[[]],[[]]+j]
        c=[self.det([z[2:]for t,z in enumerate(r)if t!=i])for i in range(4)]
        s=[]
        for j in range(5):
            z=[]
            for i,t in enumerate(c):z=self.add(z,self.mul(t,r[i][j])) if i%2==0 else self.sub(z,self.mul(t,r[i][j]))
            s.append(z)
        assert not any(s[2:])
        return s[:2]
