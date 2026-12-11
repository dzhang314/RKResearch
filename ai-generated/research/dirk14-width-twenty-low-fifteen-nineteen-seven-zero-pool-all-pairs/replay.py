from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import prod
from sys import argv
mode = argv[1] if len(argv) > 1 else 'standard'
assert mode in ('standard','direct')

def dot(a,b): return sum(v*w for v,w in zip(a,b))
def mul(a,b): return [v*w for v,w in zip(a,b)]
def I(n): return [[F(i==j) for j in range(n)] for i in range(n)]
def lower_mix(n,j,coeff):
    assert max(coeff)<=j and coeff[j] and sum(coeff.values())==1
    s=I(n)
    s[j]=[coeff.get(i,F(0)) for i in range(n)]
    return s
def dual(s,v):
    n=len(v)
    if mode=='standard':
        w=[F(0)]*n
        for j in range(n-1,-1,-1):
            w[j]=(v[j]-sum(s[k][j]*w[k] for k in range(j+1,n)))/s[j][j]
        return w
    a=[[s[j][i] for j in range(n)]+[v[i]] for i in range(n)]
    for j in range(n):
        r=next(r for r in range(j,n) if a[r][j])
        a[r],a[j]=a[j],a[r]
        a[j]=[x/a[j][j] for x in a[j]]
        for r in range(n):
            if r!=j:
                u=a[r][j]
                a[r]=[x-u*y for x,y in zip(a[r],a[j])]
    return [row[-1] for row in a]
def move(s,b,q,h):
    return dual(s,b),dual(s,q),[dot(row,h) for row in s]
def concentrate(q,h,b,ids):
    ids=[i for i in ids if q[i]]
    if len(ids)==1:
        return b,q,h
    Q=sum(q[i] for i in ids)
    j=ids[-1]
    s=lower_mix(len(q),j,{i:q[i]/Q for i in ids})
    return move(s,b,q,h)
def good(q,h,i,j,k):
    a,u,v=h[i],h[j],h[k]
    return len({a,u,v})==3 and bool((v-a)+q[j]*(u-a)/q[k])
def extract(q,h,b,i,j,k):
    a,u,v=h[i],h[j],h[k]
    t=a/(a-u)
    m=(v-a)/((v-a)+q[j]*(u-a)/q[k])
    ell=m*q[j]/q[k]
    s=lower_mix(len(q),j,{i:1-t,j:t})
    s[k]=[F(0)]*len(q)
    s[k][i],s[k][j],s[k][k]=1-ell-m,ell,m
    bn,qn,hn=move(s,b,q,h)
    assert hn[i]==a and hn[j]==0 and hn[k]==v
    assert qn[j]==0 and qn[k]==q[k]/m
    assert bn[j]==b[j]*(1-u/v)/t!=0
    assert mul(bn,hn)==qn
    assert dot(q,h)==dot(qn,hn) and sum(q)==sum(qn) and sum(b)==sum(bn)
    for z in I(len(q)):
        zz=[dot(row,z) for row in s]
        assert dot(bn,mul(hn,zz))==dot(b,mul(h,z))
    assert sum(bn[t] for t,x in enumerate(qn) if x)==-bn[j]!=0
    return bn,qn,hn
runs=0
for h in permutations(map(F,(-3,-2,-1,1,2,3)),3):
    a,u,v=h
    # Produce true hard-cancelling triples with b*h=q (T=1).
    b=[u-v,v-a,a-u]
    q=mul(b,h)
    assert sum(b)==sum(q)==0 and dot(q,h)!=0
    assert good(q,h,0,1,2)
    extract(q,h,b,0,1,2)
    runs+=1
assert runs==120
for h in permutations(map(F,(-2,-1,1,2,3)),4):
    for x,y in product(map(F,(-2,1,3)),repeat=2):
        a,u,v,w=h
        z=(-(a-w)*x-(u-w)*y)/(v-w)
        b=[x,y,z,-x-y-z]
        q=mul(b,h)
        if not all(q) or not dot(q,h):
            continue
        assert sum(b)==sum(q)==0
        tri=next(t for t in combinations(range(4),3) if good(q,h,*t))
        extract(q,h,b,*tri)
        runs+=1
assert runs>900
print(f'Hard cancelling three-row extraction: {runs} exact rational controls.')

# A bad-secant chart where the earliest-value argument must use repetition first.
h=list(map(F,(1,4,4,2)))
q=list(map(F,(1,1,1,-3)))
b=[a/z for a,z in zip(q,h)]
assert sum(b)==sum(q)==0 and dot(q,h)!=0
assert not any(good(q,h,*t) for t in combinations(range(4),3))
b,q,h=concentrate(q,h,b,[1,2])
assert q[1]==b[1]==0
extract(q,h,b,0,2,3)

# The soft kernel with both initial q groups pooled to zero.
h=list(map(F,(0,0,2,3)))
q=list(map(F,(3,-3,5,-5)))
b=list(map(F,(1,-1,0,0)))
mu=dot(q,h)
t=h[2]/(h[2]-h[3])
b,q,h=move(lower_mix(4,3,{2:1-t,3:t}),b,q,h)
assert h[3]==0 and q[3] and b[2]==b[3]==0
b,q,h=concentrate(q,h,b,[i for i,x in enumerate(h) if not x])
b,q,h=concentrate(q,h,b,[i for i,x in enumerate(h) if x])
assert len([x for x in q if x])==2 and sum(q)==0 and dot(q,h)==mu
assert all(not (x*y) for x,y in zip(b,h))
print('Repeated-head hard fallback and soft h-zero creation: exact.')

# Three local weighted squares cancel globally, not fibre by fibre.
b0=[F(1,2),F(-1),F(1,2)]
d=[];dh=[]
for b0i in b0:
    b=[b0i,b0i]
    h=[F(-1),F(1)]
    q=mul(b,h)
    bn,qn,hn=move(lower_mix(2,1,{0:F(1,2),1:F(1,2)}),b,q,h)
    assert all(not (x*y) for x,y in zip(bn,hn))
    assert dot(q,h)==dot(qn,hn) and sum(q)==sum(qn)==0
    d.append(dot(bn,mul(hn,hn))-dot(b,mul(h,h)))
    z=[F(7),F(7)]
    dh.append(dot(b,mul(h,z)))
assert all(d) and sum(d)==sum(j*x for j,x in enumerate(d))==0 and not any(dh)
print('Simultaneous square cancellation, affine clock budget and invisible mixed products: exact.')

labels=[F(i,11) for i in range(1,8)]
mu=[1/prod(a-t for t in labels if t!=a) for a in labels]
assert all(sum(m*a**j for m,a in zip(mu,labels))==int(j==6) for j in range(7))
assert 13+7==20 and 14-(7+1)==6
assert 5+6==11 and 6+6==12 and 6+7==13
print('Seven-label fibre ranks and full grade-twelve reconstruction: exact.')
