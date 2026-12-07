"""Fixed stationary-host suffix arithmetic; exact integer quotient norms."""
from itertools import combinations
from functools import reduce

def run(p, expected_roots):
    def trim(a):
        a=list(a)
        while len(a)>1 and not a[-1]:
            a.pop()
        return a
    def add(a,b):
        return trim([((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0))%p for i in range(max(len(a),len(b)))])
    def scale(a,k):
        return trim([v*k%p for v in a])
    def mul(a,b):
        c=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                c[i+j]=(c[i+j]+x*y)%p
        return trim(c)
    def rem(a,b):
        a=trim(a)
        while any(a) and len(a)>=len(b):
            q=a[-1]*pow(b[-1],-1,p)%p
            d=len(a)-len(b)
            for j,v in enumerate(b):
                a[d+j]=(a[d+j]-q*v)%p
            a=trim(a)
        return a
    def ev(a,x):
        s=0
        for v in a[::-1]:
            s=(s*x+v)%p
        return s
    def det3(A):
        a,b,c=A
        return (a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]))%p
    def norm(D,H):
        cols=[]
        for j in range(3):
            a=rem([0]*j+D,H)
            cols.append(a+[0]*(3-len(a)))
        return det3(list(map(list,zip(*cols))))
    R=tuple(y for y in range(p) if ev([-1,20,-120,300,-330,132],1-y)==0)
    assert R==expected_roots and 0 not in R and 1 not in R and 132%p
    fixed=(1,)+R
    data={}
    def record(key,poly,G):
        v=norm(poly,G)
        assert v,(p,key,poly,G)
        n,pr=data.get(key,(0,1))
        data[key]=(n+1,pr*v%p)
    for S in combinations(fixed,3):
        a,b,c=S
        s1=a+b+c
        s2=a*b+a*c+b*c
        s3=a*b*c
        P=[x%p for x in (-s3,s2,-s1,1)]
        G=[x%p for x in (-2*s3,3*s2,-4*s1,5)]
        if p==113:
            for t,u in combinations(S,2):
                N=[6*t*u%p,-4*(t+u)%p,3]
                record('first-host-ratio',N,G)
                if 1 not in S:
                    record('first-host-proper',N,G)
                    for r in fixed:
                        record('delta-fixed',[(-2*r*t*u)%p,(t*u+r*(t+u))%p,-r%p],G)
        elif 1 not in S:
            den=add(scale(P,6),[0,0,0,p-1])
            num=mul([0,1],add(scale(P,3),[0,0,-s1%p,2]))
            record('z-den',den,G)
            record('z-num',num,G)
            record('z-host',add(num,scale(mul([0,1],den),-1)),G)
            for r in fixed:
                record('z-fixed',add(num,scale(den,-r)),G)
            for t,u in combinations(S,2):
                dd=[2*t*u%p,-(t+u)%p,1]
                record('delta-den',dd,G)
                record('z-delta',add(mul(num,dd),scale(mul([0,t*u%p],den),-1)),G)
    return data
a=run(113,(7,21,57,93,107))
b=run(787,(21,253,394,535,767))
assert a=={'first-host-ratio':(60,15),'first-host-proper':(30,13),'delta-fixed':(180,33)},a
assert b=={'z-den':(10,626),'z-num':(10,784),'z-host':(10,275),'z-fixed':(60,769),'delta-den':(30,153),'z-delta':(30,16)},b
print('mod113',a)
print('mod787',b)
