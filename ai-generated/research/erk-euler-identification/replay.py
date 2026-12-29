from heapq import heappush,heappop
from itertools import count
from math import prod

class Field:
    def __init__(self,q):self.q=q
    def add(self,a,b):return a^b if self.q==4 else (a+b)%self.q
    def neg(self,a):return a if self.q==4 else -a%self.q
    def sub(self,a,b):return self.add(a,self.neg(b))
    def mul(self,a,b):
        if self.q!=4:return a*b%self.q
        out=0
        while b:
            if b&1:out^=a
            a<<=1
            if a&4:a^=7
            b>>=1
        return out
    def inv(self,a):return next(b for b in range(1,self.q) if self.mul(a,b)==1) if self.q==4 else pow(a,-1,self.q)
    def sum(self,items):
        out=0
        for x in items:out=self.add(out,x)
        return out
    def dot(self,a,b):return self.sum(self.mul(x,y) for x,y in zip(a,b))
    def mv(self,A,v):return [self.dot(row,v) for row in A]

def compositions(n,maxpart=None):
    if n==0:yield ();return
    for m in range(1,min(n,maxpart or n)+1):
        for tail in compositions(n-m,maxpart):yield (m,)+tail

def expected(part):
    h=0
    for m in part:h=m*(h+1)
    return h

def construct(field,part):
    s=1+sum(part);A=[[0]*s for _ in range(s)]
    prev=[1]+[0]*(s-1); start=1
    for m in part:
        nodes=list(range(m+1))
        for x in nodes[1:]:
            A[start+x-1]=[field.mul(x,v) for v in prev]
        prev=[0]*s
        for x in nodes:
            z=1
            for y in nodes:
                if y!=x:z=field.mul(z,field.sub(x,y))
            prev[0 if x==0 else start+x-1]=field.inv(z)
        start+=m
    b=prev.copy();b[0]=field.add(b[0],1)
    assert field.sum(b)==1
    assert all(not A[i][j] for i in range(s) for j in range(i,s))
    return A,b,prev

def first_grade(field,A,L):
    # Enumerate independent actual tree vectors in nondecreasing grade.
    # Dependence on earlier vectors cannot create a new smaller-grade
    # vector after a linear extension or bilinear rooted sum.
    s=len(A); serial=count(); queue=[]; basis=[]; echelon=[]
    def enqueue(g,v):heappush(queue,(g,next(serial),v))
    enqueue(0,[1]*s)
    while queue:
        g,_,v=heappop(queue)
        if field.dot(L,v):return g
        z=v.copy()
        for k,w in echelon:
            if z[k]:z=[field.sub(x,field.mul(z[k],y)) for x,y in zip(z,w)]
        k=next((j for j,x in enumerate(z) if x),None)
        if k is None:continue
        a=field.inv(z[k]);echelon.append((k,[field.mul(x,a) for x in z]))
        basis.append((g,v))
        enqueue(g+1,field.mv(A,v))
        for h,u in basis:
            enqueue(g+h,[field.mul(x,y) for x,y in zip(u,v)])
    return None

def closed(n):
    if n in (0,1,2,4):return {0:0,1:1,2:2,4:6}[n]
    r=n%3
    base,coeff=((3,11),(7,47),(5,23))[r]
    return (coeff*3**((n-base)//3)-3)//2

F=[0]
for n in range(1,101):
    F.append(max(m*(F[n-m]+1) for m in range(1,n+1)))
    assert F[n]==closed(n)
print("Closed form and dynamic recurrence agree through budget 100.")
for q,nmax,mmax in ((101,10,None),(4,10,3),(5,10,3)):
    field=Field(q); checks=0; stability=0
    for n in range(1,nmax+1):
        mx=0
        for part in compositions(n,mmax):
            A,b,L=construct(field,part)
            observed=first_grade(field,A,L)
            assert observed==expected(part),(q,part,observed,expected(part))
            mx=max(mx,observed);checks+=1
            if max(part)>=2:
                v=[1]*len(A)
                for k in range(1,len(A)+1):
                    v=field.mv(A,v)
                    assert field.dot(b,v)==0
                stability+=1
        assert mx==F[n]
    print(f"F{q}: {checks} compositions replayed by grade-prioritized elimination; {stability} entire Euler stability polynomials.")
print("Sharp distinguishing orders, stages 2–11:",", ".join(str(x+1) for x in F[1:11]))
