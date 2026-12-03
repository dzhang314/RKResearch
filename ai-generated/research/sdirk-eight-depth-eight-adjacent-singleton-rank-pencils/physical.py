"""Bare constant-diagonal graph controls; no claim that any fixture has order eight."""
from random import Random


def trans(a):return [list(z)for z in zip(*a)]
def mul(a,x):return [sum(v*w for v,w in zip(r,x))for r in a]
def dot(a,x):return sum(u*v for u,v in zip(a,x))
def ck(c,x,t):return [(v-t)*w for v,w in zip(c,x)]
def tri(a):
    u,v,w=a
    return sum(u[i]*(v[(i+1)%3]*w[(i+2)%3]-v[(i+2)%3]*w[(i+1)%3])for i in range(3))
def early(n,c,z,g,x):
    f=mul(n,z);u=mul(n,f);v=ck(c,f,g*(1+x))
    return [mul(n,u),mul(n,v),ck(c,v,g*(1+2*x))]
def run():
    rng=Random(826031)
    counts=[0]*5
    h=[0,1,2,3,3,4,5,6,7,8];n=10
    for serial in range(400):
        g=rng.choice((-3,-2,-1,1,2,3));x,y=(rng.randrange(-2,4)for k in range(2))
        c=[rng.randrange(-5,6) for i in h]
        c[0:3]=[g,g*(1+x),g*(1+2*x)]
        c[-3:]=[1-g*(1+2*y),1-g*(1+y),1-g]
        if serial%3==0:c[6]=c[5]
        n0=[[rng.randrange(-3,4) if a>b and rng.randrange(4)!=0 else 0 for b in h]for a in h]
        nt=trans(n0);signed=serial%2
        bs=[rng.randrange(-2,3)for i in h]
        z,r=(bs,[1]*n) if signed else ([1]*n,bs)
        u=[rng.randrange(-2,3)if k>=3 else 0 for k in h];v=[rng.randrange(-2,3)if k<=5 else 0 for k in h]
        s=mul(n0,u);w=mul(n0,s);vn=mul(nt,v)
        I,D,M=dot(v,s),dot(v,w),dot(vn,w);assert M==0 and dot(vn,s)==D
        assert I*M-dot(vn,s)*D==-D*D
        px=early(n0,c,z,g,x);py=early(nt,[1-t for t in c],r,g,y)
        assert all(f[i]==0 for f in px for i,k in enumerate(h)if k<3)
        assert all(q[i]==0 for q in py for i,k in enumerate(h)if k>5)
        for bank in ([mul(n0,f) for f in px],[s,w,ck(c,s,0)]):
            full=[[dot(q,f)for f in bank]for q in py]
            trunc=[[sum(q[i]*f[i]for i,k in enumerate(h)if k in(4,5))for f in bank]for q in py]
            assert full==trunc and tri(full)==0
        assert dot(vn,ck(c,s,0))==D*c[5] and dot(v,ck(c,w,0))==D*c[6]
        counts[0]+=1;counts[1]+=signed;counts[2]+=D!=0;counts[3]+=c[5]==c[6];counts[4]+=any(t==0 for t in bs)
    print('Physical two-site controls: fixtures, signed starts, nonzero pivots, equal singleton clocks, silent individual weights:',counts)
    print('Both original 3x3 contractions restricted literally to labels 4 and 5; determinant -D^2 of the marked-clock carrier, including D=0 controls.')


if __name__=='__main__':
    run()
