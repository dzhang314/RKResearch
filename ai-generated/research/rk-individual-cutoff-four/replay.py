from fractions import Fraction as Q
from itertools import product
from random import Random

def construct(T,M,B,L,D,E,F,G):
    T,M,B,L,D,E,F,G=map(Q,(T,M,B,L,D,E,F,G))
    if not any((M,B,D,L,E)):
        x,y,z,w=map(Q,(1,2,2,2))
        a,b,c,d=map(Q,(0,1,1,-2))
        k,m,n=map(Q,(0,2,1))
    else:
        x,w=next((Q(x),Q(w)) for x,w in ((1,2),(1,3),(2,3))
                 if E-w*L or D-(x+w)*B+x*w*M)
        y,z=Q(4),Q(5)
        d=next(Q(d) for d in (1,2) if D-(x+y)*B+x*y*M-d*w*(w-x)*(w-y))
        mom=(M-d*w,B-d*w*w,D-d*w**3)
        def weight(r,s,t):
            M0,B0,D0=mom
            return (D0-(s+t)*B0+s*t*M0)/(r*(r-s)*(r-t))
        a,b,c=weight(x,y,z),weight(y,x,z),weight(z,x,y)
        k=Q(not (E-w*L))
        m=(E-w*L-b*(y-w)*k)/(c*(z-w))
        n=(L-b*k-c*m)/d
    U,V=y*(y-x),z*(z-x)
    det=U*m-V*k
    e=(m*(F-x*L)-V*G)/(d*det)
    f=(U*G-k*(F-x*L))/(d*det)
    A=[[0]*5,[x,0,0,0,0],[y-k/x,k/x,0,0,0],
       [z-m/x,m/x,0,0,0],
       [w-(n-y*e-z*f)/x-e-f,(n-y*e-z*f)/x,e,f,0]]
    return A,[T-a-b-c-d,a,b,c,d]

leaf=()
chain=(leaf,)
bush=(leaf,leaf)
chain3=(chain,)
trees=[leaf,chain,bush,chain3,(leaf,leaf,leaf),(leaf,chain),(bush,),(chain3,)]
def read(A,b):
    def phi(t):
        v=[Q(1)]*len(b)
        for branch in t:
            u=phi(branch)
            v=[old*sum(a*x for a,x in zip(row,u)) for old,row in zip(v,A)]
        return v
    return tuple(sum(x*y for x,y in zip(b,phi(t))) for t in trees)

rng=Random(47)
count=0
for target in product((-1,0,1),repeat=8):
    A,b=construct(*target)
    assert read(A,b)==target
    count+=1
for _ in range(1000):
    target=tuple(Q(rng.randint(-20,20),rng.randint(1,10)) for _ in range(8))
    A,b=construct(*target)
    assert read(A,b)==target
    count+=1
print(f'{count} exact individual prescriptions reconstructed')
for _ in range(1000):
    A=[[Q(rng.randint(-20,20),rng.randint(1,10)) if j<i else Q(0)
        for j in range(4)] for i in range(4)]
    b=[Q(rng.randint(-20,20),rng.randint(1,10)) for _ in range(4)]
    T,M,B,L,D,E,F,G=read(A,b)
    x,z=sum(A[1]),sum(A[3])
    assert (E-z*L)*(F-x*L)==G*(D-(x+z)*B+x*z*M)
print('1000 exact four-stage identity replays')
