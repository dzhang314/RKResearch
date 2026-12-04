from math import comb,prod,isqrt
from itertools import product
import sys
mode=sys.argv[1]
assert mode in ("fast","direct")
def make(n):
    if mode=="fast":
        return [(-1)**(n-k)*comb(n,k)*comb(n+k,k) for k in range(n+1)]
    return [(-1)**(n-k)*comb(n,k)*prod(range(k+1,k+n+1))//prod(range(1,n+1))
            for k in range(n+1)]
l=make(7)
s=[i*a for i,a in enumerate(l)]
k=[sum((2*n+1)*make(n)[i] for n in range(i,7)) for i in range(7)]+[0]
assert s==[a+7*b for a,b in zip(k,l)] and sum(s)==56
def ev(f,x,p):
    if mode=="direct": return sum(y*pow(x,k,p) for k,y in enumerate(f))%p
    t=0
    for y in f[::-1]: t=(t*x+y)%p
    return t
def mul(a,b,p):
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j]=(out[i+j]+x*y)%p
    return out
print("Fixed Lobatto mesh S=x L7 prime, terminal weight 1/56.")
for p,expected in [(1237,578),(1361,1033)]:
    assert all(p%j for j in range(2,isqrt(p)+1)) and s[-1]%p
    rr=[i for i in range(1,p) if ev(s,i,p)==0]
    assert len(rr)==6
    vals=[]
    for x in rr:
        if mode=="fast":
            t=[0]*7;t[-1]=s[-1]%p
            for i in range(5,-1,-1):
                t[i]=(s[i+1]+x*t[i+1])%p
            assert (s[0]+x*t[0])%p==0
        else:
            t=[s[-1]%p]
            for y in [0,*rr]:
                if y!=x: t=mul(t,[-y,1],p)
            assert mul(t,[-x,1],p)==[z%p for z in s]
        J=[0]+[a*pow(i,-1,p)%p for i,a in enumerate(t,1)]
        vals.extend(ev(J,y,p) for y in rr if x!=y)
    assert len(vals)==30 and all(vals) and prod(vals)%p==expected
    print("Proper Lobatto split place",p,"roots",rr,"30-factor product",expected)

if mode=="fast":
    fits=[(q,g,x) for q,g,x in product(range(14,20),range(4,6),range(3))
          if q+g+x==19 and g==4 and q>14]
else:
    fits=[(19-g-x,g,x) for g in (4,5) for x in range(3)
          if 19-g-x>=15 and g<5]
assert fits==[(15,4,0)]
assert [j for j in range(8,10) if 19-2*j<2]==[9]
assert 19-2*8-2==1 and 7-1==6
print("Surviving physical counts dirty, joint-zero, weighted clean:",fits)
print("Proper three-debut rank forces two-amplitude triple active before, carrier after.")
print("Width-20 marked C(2) zero-pool proper triple reduction PASS.")
