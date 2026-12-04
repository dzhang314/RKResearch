from fractions import Fraction as Q
from itertools import combinations
def alg(t):
    return 715*t**6-1001*t**4+385*t*t-35
def root(a,b):
    a,b=Q(a,1000),Q(b,1000)
    sa=alg(a)>0
    assert sa != (alg(b)>0)
    for _ in range(140):
        c=(a+b)/2
        if (alg(c)>0)==sa:a=c
        else:b=c
    return a,b
def const(x):
    return Q(x),Q(x)
def add(u,v):
    return u[0]+v[0],u[1]+v[1]
def neg(u):
    return -u[1],-u[0]
def sub(u,v):
    return add(u,neg(v))
def mul(u,v):
    aa=tuple(x*y for x in u for y in v)
    return min(aa),max(aa)
def scale(u,q):
    return mul(u,const(q))
def nonzero(u):
    return u[0]>0 or u[1]<0
def div(u,v):
    assert nonzero(v)
    return mul(u,(1/v[1],1/v[0]))
def mulfac(p,a,b):
    out=[const(0)]*(len(p)+1)
    for i,x in enumerate(p):
        out[i]=add(out[i],mul(x,b))
        out[i+1]=add(out[i+1],mul(x,a))
    return out
roots=[root(363,364),root(677,678),root(899,900)]
nodes=[const(0)]+[scale(add(const(1),neg(x)),Q(1,2)) for x in roots[::-1]]+[const(Q(1,2))]+[scale(add(const(1),x),Q(1,2)) for x in roots]
def moments(S,a,n):
    p=[const(1)]
    for i in S:
        p=mulfac(p,nodes[a],neg(nodes[i]))
    out=[]
    for k in range(n):
        z=const(0)
        for j,x in enumerate(p):
            z=add(z,scale(x,Q(1,j+k+1)))
        out.append(z)
    return out
counts=[0,0,0,0]
false=[]
for a in range(1,8):
    for k in range(2,8):
        for rest in combinations([i for i in range(1,8) if i!=a],k-2):
            S=(0,a)+rest
            J=moments(S,a,max(2,8-k))
            counts[0]+=1
            if not any(nonzero(j) for j in J[:8-k]):
                false.append(('active-only',a,S,[(float(x),float(y)) for x,y in J]))
            if k<=5:
                counts[1]+=1
                if not any(nonzero(sub(mul(J[i],J[i+2]),mul(J[i+1],J[i+1]))) for i in range(6-k)):
                    false.append(('inc-extra',a,S,[(float(x),float(y)) for x,y in J]))
            if k==6:
                counts[2]+=1
                if not nonzero(J[0]):
                    false.append(('domain',a,S,[(float(x),float(y)) for x,y in J]))
for rest in combinations(range(1,8),5):
    S=(0,)+rest
    vals={}
    for a in rest:
        J=moments(S,a,2)
        if nonzero(J[0]):
            vals[a]=mul(nodes[a],div(J[1],J[0]))
    for a,b in combinations(rest,2):
        counts[3]+=1
        if a not in vals or b not in vals or not nonzero(sub(vals[a],vals[b])):
            false.append(('coincident chi',a,b,S))
print('case counts',counts,'failures',len(false))
assert not false, false
nslope=0
s_bad=[]
for y in range(8):
    cand=[]
    S=[i for i in range(8) if i!=y]
    for a in range(1,8):
        if a==y: continue
        den=moments(range(8),a,1)[0]
        num=moments(S,a,1)[0]
        if not nonzero(den) or not nonzero(num):
            s_bad.append(('guard',a,y))
        else:
            cand.append((a,div(num,den)))
    for (a,k),(b,l) in combinations(cand,2):
        nslope+=1
        if not nonzero(sub(k,l)):
            s_bad.append(('equal slope',a,b,y))
print('slope cases',nslope,'failures',len(s_bad))
assert not s_bad, s_bad
assert counts == [441,294,105,210] and nslope == 126
