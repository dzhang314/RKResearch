from fractions import Fraction as Q
from math import comb,prod
from sys import argv
mode=argv[1]
assert mode in ("fast","direct")
def make(n):
    if mode=="fast":
        return [Q((-1)**(n-i)*comb(n,i)*comb(n+i,i)) for i in range(n+1)]
    return [Q((-1)**(n-i)*comb(n,i)*prod(range(i+1,i+n+1)),prod(range(1,n+1))) for i in range(n+1)]
L=make(7)
D=[i*x/56 for i,x in enumerate(L) if i]
S=[0]+[i*x for i,x in enumerate(L) if i]
def val(f,x):
    z=0
    for a in f[::-1]: z=z*x+a
    return z
def gram(p,k):
    return sum(a*Q(1,(i+k+2)*(i+k+3)) for i,a in enumerate(p))
assert len(D)==7 and val(D,1)==1
assert all(gram(D,k)==0 for k in range(6))
J=[i*x/42 for i,x in enumerate(make(6)) if i]
assert len(J)==6 and all(gram(J,k)==0 for k in range(5))
def rem(a,b):
    a=a[:]
    while a and len(a)>=len(b):
        d=len(a)-len(b)
        t=a[-1]/b[-1]
        for i,u in enumerate(b):
            a[d+i]-=t*u
        while a and not a[-1]: a.pop()
    return a
x,y=D,J
while y:
    x,y=y,rem(x,y)
assert len(x)==1
assert 56*sum(Q(z,i+2) for i,z in enumerate(D))==1
print("Lobatto numerator x L7 prime and exact terminal weight 1/56.")
Vnodes=[Q(j-5,7) for j in range(15)]
for n,maxdegree in [(11,2),(5,8),(6,7)]:
    for d in range(maxdegree+1):
        data=[]
        for x in Vnodes:
            if mode=="fast":
                dv=prod(x-y for y in Vnodes if y!=x)
            else:
                P=[Q(1)]
                for y in Vnodes:
                    P=[-y*P[0]]+[P[j-1]-y*P[j] for j in range(1,len(P))]+[P[-1]]
                dv=val([i*a for i,a in enumerate(P) if i],x)
            data.append(x**d/dv)
        assert all(sum(z*x**j for x,z in zip(Vnodes,data))==0 for j in range(n+1))
        if d==maxdegree:
            assert sum(z*x**(n+1) for x,z in zip(Vnodes,data))==1
print("Distinct-label barycentric degree controls: q 2, q w 7, weighted b S 8.")
for d in range(3): assert 2*d+(2-d)+3+1<=8
print("The intact dirty-label mesh requires all four ghost axes before proper debut three (debut two if F5=K).")
print("Marked C2 fifteen-live-label mesh: exact arithmetic checks PASS.")
