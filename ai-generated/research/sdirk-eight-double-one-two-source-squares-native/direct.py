"""Literal strict rows, true source taps, triples of weights and the two raw square equations."""
from itertools import combinations
def solve(A,b,p):
    A=[r[:]+[x] for r,x in zip(A,b)];n=len(b)
    for i in range(n):
        j=next(k for k in range(i,n) if A[k][i]%p);A[i],A[j]=A[j],A[i]
        d=pow(A[i][i]%p,-1,p);A[i]=[x*d%p for x in A[i]]
        for j in range(n):
            if j!=i:d=A[j][i];A[j]=[(x-d*y)%p for x,y in zip(A[j],A[i])]
    return [r[-1] for r in A]
def dot(x,y,p):return sum(a*b for a,b in zip(x,y))%p
def mv(A,v,p):return [dot(r,v,p) for r in A]
cases=free=paid=0
for p in (17,23,31,41,47,71,73,79,89,97):
    roots=[r for r in range(p) if (r*r-2*r-1)%p==0];assert len(roots)==2
    for a,b in (roots,roots[::-1]):
        for t in range(1,6):
            for g in (2,5):
                h=[z*g%p for z in (0,a,b,0,t,1,t+2,3,0,t+1)]
                N=[[0]*10 for i in h];N[1][0]=h[1];N[2][0]=h[2]
                for i in range(3,10):
                    nh=mv(N,h,p);Y=(h[i]**2-2*g*h[i]-g*g)*pow(2,-1,p)%p
                    for j in range(3,i):N[i][j]=(7*i+3*j+g+t)%p
                    F=[[1]*10,h,[(2*x*x-y)%p for x,y in zip(h,nh)]]
                    rhs=[h[i],Y,h[i]*Y];N[i][:3]=solve([r[:3] for r in F],[(v-dot(r,N[i],p))%p for r,v in zip(F,rhs)],p)
                A=[[((g if i==j else 0)+N[i][j])%p for j in range(10)] for i in range(10)]
                c=mv(A,[1]*10,p);d=[(2*y-x*x)%p for x,y in zip(c,mv(A,c,p))];assert d==[g*g%p]+[0]*9
                V=mv(N,mv(N,mv(N,[1]*10,p),p),p);tap=[r[0] for r in N]
                sig=[(6*v+(4*g-z)*(z*z-2*g*z-g*g)+4*g*g*z)%p for z,v in zip(h,V)]
                assert [(q+4*g**3*int(i==0)-4*g*g*r)%p for i,(q,r) in enumerate(zip(sig,tap))]==[0]*10
                for k in (0,1):
                    test=[x**k%p for x in c]
                    mass=[(t+7*i+1)%p if i%4 else 0 for i in range(10)]
                    assert dot(mass,[x*x*y for x,y in zip(sig,test)],p)==(4*g*g)**2*dot(mass,[x*x*y for x,y in zip(tap,test)],p)%p
                    free+=1
                ft=[z*z%p for z in tap];ct=[x*r%p for x,r in zip(c,ft)]
                for i,j,k in combinations(range(1,10),3):
                    ms=[(ft[j]*ct[k]-ft[k]*ct[j])%p,(ft[k]*ct[i]-ft[i]*ct[k])%p,(ft[i]*ct[j]-ft[j]*ct[i])%p]
                    if not any(ms):continue
                    for exp in (0,1):assert dot(ms,[c[s]**exp*sig[s]**2 for s in (i,j,k)],p)==0
                    paid+=1
                cases+=1
print('literal ten-row strict matrices with both first-donor orders, repeated source clock and genuine later skips:',cases)
print('raw marked and unmarked square comparisons:',free,'; nonzero sparse triples paying both actual source-tap squares:',paid)
