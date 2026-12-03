"""Literal matrix reads plus a collision- and zero-mass stress test; stdlib only."""
from itertools import product
import random
rng=random.Random(8210347)
height=[0,1,1,2,3,4,5,6,6,7];n=len(height)
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
times=lambda a,b:[x*y for x,y in zip(a,b)]
scale=lambda a,k:[x*k for x in a]
sub=lambda a,b:[x-y for x,y in zip(a,b)]
neg=lambda a:[-x for x in a]
def check(N,c,b,g):
    f=lambda v:[dot(row,v) for row in N]
    t=lambda v:[dot(col,v) for col in zip(*N)]
    ones=[1]*n
    def column(w):
        v=ones
        for op in w:v=f(v) if op is None else [(x-op)*z for x,z in zip(c,v)]
        return v
    def covector(w):
        v=b
        for op in reversed(w):v=t(v) if op is None else [z*(x-op) for z,x in zip(v,c)]
        return v
    def V(w):return dot(b,column(w))
    x=c[3];y=c[6];hop=[None];s=hop*3;u=hop*4;v=hop*2+[x];w=[y]+hop*2
    left=sub(scale(covector(w),V(u+s)),scale(covector(s),V(u+w)))
    right=sub(scale(column(v),V(s+u)),scale(column(s),V(v+u)))
    assert not any(left[i] for i in range(n) if height[i]>3)
    assert not any(right[i] for i in range(n) if height[i]<4)
    F=lambda l:V(u+s)*V(l+w)-V(u+w)*V(l+s)
    R=lambda l:V(s+u)*V(v+l)-V(v+u)*V(s+l)
    h=[i-g for i in c];j=[1-g-i for i in c];Y=f(f(ones));W=t(t(b))
    for k in range(5):
        assert F([g]*k)==dot(left,[z**k for z in h])
        assert (-1)**k*R([1-g]*k)==dot(right,[z*zz**k for z,zz in zip(b,j)])
    assert [F(hop*2),F(hop*2+[g])]==[dot(left,Y),dot(left,times(Y,h))]
    assert [R(hop*2),-R([1-g]+hop*2)]==[dot(right,W),dot(right,times(W,j))]
    return any(left),any(right)
tally=[0,0]
for it in range(120):
    g=rng.choice([-2,-1,1,2,3]);N=[[rng.choice([-2,-1,0,1,2]) if height[j]<height[i] else 0 for j in range(n)] for i in range(n)]
    c=[g+sum(v) for v in N];b=[rng.choice([-2,-1,0,0,1,2]) for _ in range(n)]
    x,y=check(N,c,b,g);tally[0]+=x;tally[1]+=y
print('120 literal ten-row matrices; 1680 separate moment reads; nonzero banks by side',*tally)
p=101
shapes=[0,0,0];count=0
for trial in range(5000):
    g=rng.randrange(1,p);a=rng.randrange(p);B=(g*g+2*g*a-a*a)%p
    x=rng.choice([0,a,2*g-a,rng.randrange(p)])%p;y=rng.choice([x,a,2*g-a,rng.randrange(p)])%p
    H=[0,a,(2*g-a)%p,x,y];k=[(g*g+2*g*t-t*t)%p for t in H]
    z=[rng.choice([0,0,rng.randrange(1,p)]) for _ in H];q=k[:3]+[rng.randrange(p),rng.randrange(p)]
    r=[rng.randrange(p) for _ in H];loc=next((i for i in range(4,-1,-1) if z[i]*q[i]%p),None)
    if loc is None:continue
    r[loc]=0;r[loc]=-sum(e*w*u*u for e,w,u in zip(r,z,q))*pow(z[loc]*q[loc]**2,-1,p)%p
    Y=[w*(v-c)*pow(2,-1,p)%p for w,v,c in zip(z,q,k)]
    I=lambda u:sum(e*w*v for e,w,v in zip(r,z,u))%p
    k2=I([v*v for v in k]);rho=[(r[i]*Y[i])%p for i in [3,4]]
    M=[];D=[]
    for i,j in ((3,4),(4,3)):
        cc=[t*(t*t-2*g*t+B-g*g)*(t-H[j])%p for t in H]
        M.append(I(cc));D.append(cc[i]);assert M[-1]==r[i]*z[i]*D[-1]%p
    A=k2+4*dot(k[3:],rho)
    assert not (A*M[0]*M[1]+4*rho[0]**2*D[0]*M[1]+4*rho[1]**2*D[1]*M[0])%p
    count+=1;shapes[0]+=x==y;shapes[1]+=0 in z;shapes[2]+=0 in M
assert count>3500 and min(shapes)>500
print(count,'exact two-site controls in F_101; collided singleton clocks / zero starting coordinates / zero contact moments',*shapes)
