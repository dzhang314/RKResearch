"""Polynomial old-shape gate for the regular degree-six live-D1 fold."""
from functools import reduce


def ev(p,x):
    y=0*x
    for c in reversed(p):
        y=y*x+c
    return y


def mul(a,b):
    return [sum(a[i]*b[k-i] for i in range(max(0,k-len(b)+1),min(k+1,len(a))))
            for k in range(len(a)+len(b)-1)]


def add(a,b):
    return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)
            for i in range(max(len(a),len(b)))]


def scale(a,x):
    return [t*x for t in a]


def moment(p,k=0):
    return sum(t/(j+k+1) for j,t in enumerate(p))


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def hull(s):
    return reduce(mul,([-x,1+0*x] for x in s),[1])


def interpolation(s,v):
    P=[0*s[0]]
    for i,t in enumerate(s):
        h=hull(s[:i]+s[i+1:])
        P=add(P,scale(h,v[i]/ev(h,t)))
    return P


def division(p,q):
    """Quotient/remainder by monic q, omitting the exact top cancellations."""
    a=list(p)
    n=len(q)-1
    out=[0*q[0]]*max(0,len(a)-n)
    for k in range(len(out)-1,-1,-1):
        top=a.pop()
        out[k]=top
        for j in range(n):
            a[k+j]-=top*q[j]
    return out, a+[0*q[0]]*max(0,n-len(a))


def solve(matrix,b,live):
    n=len(matrix)
    a=[list(row)+[t] for row,t in zip(matrix,b)]
    piv=[]
    for i in range(n):
        j=next(j for j in range(i,n) if live(a[j][i]))
        a[i],a[j]=a[j],a[i]
        p=a[i][i]
        piv.append(p)
        a[i]=[t/p for t in a[i]]
        for j in range(n):
            if j!=i:
                v=a[j][i]
                a[j]=[t-v*u for t,u in zip(a[j],a[i])]
    return [row[-1] for row in a],piv


def divided_integral(p,B):
    return [sum(p[k]*moment(B,k-1-j) for k in range(1+j,len(p))) for j in range(len(p)-1)]


def gate(a,y,x,live):
    O=0*a
    I=1+O
    sites=[I,I-a,I-2*a,I-a*x,y]
    B=hull(sites)
    I0=interpolation(sites,[O,I/2688,653*I/924,O,O])  # normalized by a^7
    M=[[moment(B,k+j) for k in range(7)] for j in range(3)]
    M += [[moment(B,k+j+1)/(k+1) for k in range(7)] for j in range(2)]
    p,pivM=solve([row[:5] for row in M],[-row[5] for row in M],live)
    q,_=solve([row[:5] for row in M],[-row[6] for row in M],live)
    p += [I,O]
    q += [O,I]
    Bp,Bq=mul(B,p),mul(B,q)
    e2=moment(Bp,3)
    e1=moment(Bp,4)-moment(Bq,3)
    e0=moment(Bp,5)-moment(Bq,4)+q[4]*moment(Bp,3)-p[4]*moment(Bq,3)
    assert live(e2)
    Q=[e0/e2,e1/e2,I]
    QI=mul(Q,I0)
    gram=[[moment(B,i+j) for i in range(5)] for j in range(5)]
    P,pivG=solve(gram,[-moment(QI,j) for j in range(5)],live)
    S=add(mul(B,P),QI)
    rem=lambda f:division(f,Q)[1]
    def mat(f):
        u,v=rem(f),rem([O]+f)
        return [[u[0],v[0]],[u[1],v[1]]]
    Mp,MB=mat(p),mat(B)
    U=divided_integral
    hp,pivp=solve(Mp,rem(U(p,B)),live)
    C,pivb=solve(MB,rem(add(U(B,B),hp)),live)
    f=[]
    for S1 in (S,[O]+S):
        f.append(moment(division(S1,Q)[0])-rem(mul(S1,C))[1])
    return f, {"Q":Q,"B":B,"C":C,"S":S,"p":p,"q":q,"sites":sites,"e2":e2,
               "I0":I0,"P":P,"pivM":pivM,"pivG":pivG,"pivp":pivp,"pivb":pivb,
               "detp":Mp[0][0]*Mp[1][1]-Mp[0][1]*Mp[1][0],
               "detB":MB[0][0]*MB[1][1]-MB[0][1]*MB[1][0]}
