"""Exact conditional controls on literal N=A-gI, row sums c, and signed reverse b. Not order-eight fixtures."""
from random import Random

def tr(a):return list(zip(*a))
def mul(a,x):return [sum(t*w for t,w in zip(row,x))for row in a]
def dot(a,x):return sum(t*w for t,w in zip(a,x))
def cm(c,t,x):return [(a-t)*b for a,b in zip(c,x)]
def det(a):
    x,y,z=a
    return sum(x[j]*(y[(j+1)%3]*z[(j+2)%3]-y[(j+2)%3]*z[(j+1)%3])for j in range(3))
def readings(rows,cols):return [[dot(r,c)for c in cols]for r in rows]
def cubic(n,c,z,i,j):
    v=mul(n,z);q=cm(c,c[i],v)
    return [mul(n,mul(n,v)),mul(n,q),cm(c,c[j],q)]
def head(n,c,z,g,i):
    t=c[i]-g;v=mul(n,z);q=mul(n,v)
    return [g*g*(3*t-2*g)*a-(4*t*g*g-(g*g+2*g*t-t*t)*(2*g-t))*b
            for a,b in zip(cm(c,c[i],v),q)]
def after(n,c,z):
    v=mul(n,z)
    return [v,mul(n,v),cm(c,0,v)]
def fixture(m,serial,rng):
    h=8 if m else 9; labels=list(range(h+1));slack=m and bool(serial%2)
    if m:
        where=rng.randrange(1,9) if slack else m
        labels.insert(where,-1)
    spine=[labels.index(j)for j in range(h+1)];levels=[m if j==-1 else j for j in labels]
    n=[[rng.randrange(-3,4) if j<i and levels[j]<levels[i] else 0
        for j in range(10)]for i in range(10)]
    for i,j in zip(spine[1:],spine):n[i][j]=rng.choice([-3,-2,-1,1,2,3])
    if m:
        x=labels.index(-1)
        if slack:
            for j in range(10):n[x][j]=n[j][x]=0
            n[x][spine[0]]=1;n[spine[-1]][x]=-1
        else:n[x][spine[m-1]]=1;n[spine[m+1]][x]=-1
    g=rng.choice([-3,-2,-1,1,2,3]);u=rng.choice([1,2]);v=rng.choice([1,2])
    w=[rng.randrange(-2,3)for _ in range(10)]
    for i in spine[-4:]:w[i]=rng.choice([-1,1])
    front_count=4 if not m and serial%4 in (1,3) else 3
    rear_count=4 if not m and serial%4 in (2,3) else 3
    for j in range(1,front_count):
        i=spine[j];n[i]=[0]*10
        for k in range(j):n[i][spine[k]]=g*u
    for j in range(1,rear_count):
        i=spine[-1-j]
        for k in range(j):
            r=spine[-1-k];n[r][i]=g*v*w[i]*w[r]
    for j in range(rear_count):
        i=spine[-1-j];n[i][spine[0]]+=(1-g*(1+j*v))-(g+sum(n[i]))
    if serial%3==0:
        aa,zz=(3,4)if m==5 else(4,5)
        a,z=spine[aa],spine[zz];n[z][spine[0]]+=sum(n[a])-sum(n[z])
    c=[g+sum(row)for row in n];r=[1-e for e in c];nt=tr(n)
    assert all(n[i][j] for i,j in zip(spine[1:],spine)) and w[spine[-1]]
    assert all(i>j and levels[i]>levels[j] for i in range(10)for j in range(10)if n[i][j])
    assert [c[i]for i in spine[:3]]==[g,g*(1+u),g*(1+2*u)]
    assert [r[i]for i in reversed(spine[-3:])]==[g,g*(1+v),g*(1+2*v)]
    x=head(n,c,[1]*10,g,spine[1]);y=head(nt,r,w,g,spine[-2])
    assert all(z==0 for z,i in zip(x,levels)if i<3) and all(z==0 for z,i in zip(y,levels)if i>h-3)
    P=cubic(n,c,[1]*10,spine[1],spine[2]);Q=cubic(nt,r,w,spine[-2],spine[-3])
    return n,c,r,w,spine,levels,x,y,P,Q

def restrict(rows,cols,levels,left,right):
    slots=[k for k,h in enumerate(levels)if left<=h<=right];assert len(slots)==2
    a=readings(rows,cols)
    assert a==[[sum(r[k]*c[k]for k in slots)for c in cols]for r in rows]
    assert det(a)==0
def main():
    rng=Random(8035026)
    for m in (3,5):
        counts=[0]*5
        for j in range(180):
            n,c,r,w,p,l,x,y,P,Q=fixture(m,j,rng)
            cols=[mul(n,t)for t in P];rows=[mul(tr(n),t)for t in Q]
            assert readings(Q,cols)==readings(rows,P)
            if m==3:
                restrict(Q,cols,l,4,5);restrict(Q,after(n,c,x),l,4,5);kl,kr=4,5
            else:
                restrict(rows,P,l,3,4);restrict(after(tr(n),r,y),P,l,3,4);kl,kr=3,4
            counts[0]+=1;counts[1]+=bool(j%2);counts[2]+=any(t==0 for t in w)
            counts[3]+=c[p[kl]]==c[p[kr]];counts[4]+=any(n[a][b]for a in range(10)for b in range(10)if l[a]>l[b]+1)
        print('attained',m,'original fixtures, retimed extra, a silent individual weight, equal overlap clocks, skipping edges:',counts)
    print('Each full 3-by-3 original J and oriented L read equals its literal two-site restriction. Graph/word tests only, not candidate tableaux.')
if __name__=='__main__':main()
