"""Exact original moving separated-p three-equation evaluator."""
from functools import reduce
from math import prod

def oldshape(s0,t):
    nu=-t*t*(8*s0**5*t-44*s0**5+32*s0**4*t+16*s0**4-8*s0**3*t**3-9*s0**3*t*t+20*s0**3*t+24*s0**3+12*s0*s0*t**3-24*s0*s0*t*t-36*s0*s0*t+12*s0*t*t-12*s0*t+9*t*t)/(3*(s0-1)*(4*s0*s0-3)*(3*s0*s0-s0-1))
    tau=4*s0*(s0+1)*(2*s0**3*t-6*s0**3+2*s0*s0*t*t+2*s0*s0*t-3*s0*t*t+6*s0-3*t)/((s0+3)*(4*s0**3-5*s0*s0*t+s0*s0-3*s0+3*t))
    return nu,tau

def sys3(X,Q,ret=None):
    s0,t,v,u=X
    nu,tau=oldshape(s0,t)
    p,t0,s=1/tau,t/tau,s0/tau
    zs=s0**4/(4*s0*s0-3)
    live=(p,t0,s)
    weak=Q(0);one=Q(1)
    def add(a,b):
        return [(a[i]if i<len(a)else weak)+(b[i]if i<len(b)else weak)for i in range(max(len(a),len(b)))]
    def sc(a,c):return [c*z for z in a]
    def sub(a,b):return add(a,sc(b,-1))
    def mul(a,b):
        c=[weak]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):c[i+j]=c[i+j]+x*y
        return c
    def nod(S):
        return reduce(mul,([-z,one]for z in S),[one])
    def ev(A,x):
        r=weak
        for c in reversed(A):r=r*x+c
        return r
    def I(A,U=one):
        return U*ev([v/(i+1)for i,v in enumerate(A)],U)
    def solve(A,b):
        R=[list(r)+[q]for r,q in zip(A,b,strict=True)]
        for i in range(len(R)):
            c=R[i][i]
            if ret=="pivots":piv.append(c)
            R[i]=[u/c for u in R[i]]
            for j in range(len(R)):
                if j!=i:
                    R[j]=[x-R[j][i]*y for x,y in zip(R[j],R[i],strict=True)]
        return [r[-1]for r in R]
    ll=[sc(nod(z for j,z in enumerate(live)if j!=i),
           1/prod(y-z for j,z in enumerate(live)if i!=j))for i,y in enumerate(live)]
    R=[weak,one]
    B0=nod((weak,*live))
    B1=[weak]
    for a,P,y in zip((one,nu,zs),ll,live,strict=True):B1=add(B1,sc(mul(R,P),a/y))
    slots=(p,t0,s,v,weak,one)
    P=nod(slots)
    C=[nod(z for j,z in enumerate(slots)if i!=j)for i in range(4)]
    basis=[[one],[-one,2*one],[one,-6*one,6*one],[-one,12*one,-30*one,20*one],[one,-20*one,90*one,-140*one,70*one]]
    def in_shift(A):
        return [I(mul(A,k))for k in basis]
    mm=[in_shift(P),in_shift(mul(R,P))]
    vv=[in_shift(a) for a in C]
    lpt=(t0-s)/(t0-p);ltt=(s-p)/(t0-p)
    mm.append([zs*vv[2][j]-lpt*vv[0][j]-nu*ltt*vv[1][j]for j in range(5)])
    LH=[ev(L,v) for L in ll]
    vvB=[[I(B,y)for y in live]for B in (B0,B1)]
    for k,B in enumerate((B0,B1)):
        mm.append([vv[3][j]*I(B,v)-sum(LH[i]*vv[i][j]*vvB[k][i]for i in range(3))for j in range(5)])
    piv=[]
    sol=solve([r[:-1]for r in mm[:4]],[-r[-1]for r in mm[:4]])+[one]
    residual=sum(a*b for a,b in zip(mm[-1],sol,strict=True))
    Q4=[weak]
    for a,base in zip(sol,basis,strict=True):Q4=add(Q4,sc(base,a))
    assert len(Q4)==5
    F10=mul(P,Q4)
    gg=[sum(a*b for a,b in zip(row,sol,strict=True)) for row in vv]
    g=gg[-1]
    z=(gg[0]*(t0-v)+nu*gg[1]*(v-p))/(g*(t0-p))
    W=add(sc(B0,z-ev(B1,v)),sc(B1,ev(B0,v)))
    # synthetic divided difference, evaluating at u only after Q4(u)=0
    Qd=[];old=weak
    for c in reversed(F10[1:]):old=old*u+c;Qd.append(old)
    gu=I(list(reversed(Qd)))
    sixth=gu*I(W,u)-sum(gg[i]*ev(ll[i],u)*I(W,y)for i,y in enumerate(live))
    if ret=="details":return Q4,F10,gg,(p,t0,s,v,u),nu,tau,W,sol
    if ret=="pivots":return piv
    return [residual,ev(Q4,u),sixth]
