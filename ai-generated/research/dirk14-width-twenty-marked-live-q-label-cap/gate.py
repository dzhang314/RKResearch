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
print("Reference proper clean mesh S=x L7 prime (not an assumption on other raw clocks).")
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

for n in (15,16,17,18,19):
    ghosts=0
    seq=[]
    for k in (2,3,4,5):
        if ghosts>19-n:
            break
        m=1+19-n-ghosts
        assert m+k<=7
        ghosts=k-1
        seq.append((k,m,ghosts))
    assert ghosts>=19-n
    print("Non-C2 terminal contrast at dirty-label count",n,seq)
for retained_clean in (0,1,2):
    m=1+retained_clean
    assert m+4<=7
    if m+5<=7:
        assert retained_clean<=1
    else:
        assert m==3 and m+5+5==13 and m+3+5==11
print("C2 n=15: only zero weighted clean rows and four joint ghosts remain.")
print("Marked live label cap and physical singleton reduction PASS.")
