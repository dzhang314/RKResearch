"""Independent coefficient check: use multiplication matrices, no symbolic library."""
from pathlib import Path
from math import comb, lcm
from itertools import count
p=1033
scale=lcm(*range(1,10))
K7=[(-1)**(7-i)*comb(7,i)*comb(8+i,7)%p for i in range(8)]
K8=[(-1)**(8-i)*comb(8,i)*comb(9+i,8)%p for i in range(9)]
def ev(c,x):
    y=0
    for t in reversed(c): y=(y*x+t)%p
    return y
def mod(v):
    return [z%p for z in v]
def mat(w,q):
    n=len(q)-1
    assert q[-1]==1 and n==7
    def rem(f):
        f=[*f]+[0]*n
        while len(f)>n:
            c=f.pop()
            for j in range(n):
                f[len(f)-n+j]=(f[len(f)-n+j]-c*q[j])%p
        return f
    col=rem(w)
    cols=[]
    for i in range(n):
        cols.append(col)
        col=rem([0]+col)
    return list(zip(*cols))
def det(M):
    A=[list(r) for r in M]; z=1
    for i in range(7):
        j=next((k for k in range(i,7) if A[k][i]),None)
        if j is None:return 0
        if j!=i:
            A[i],A[j]=A[j],A[i]; z=-z
        d=A[i][i]; z=z*d%p
        for j in range(i+1,7):
            c=A[j][i]*pow(d,-1,p)%p
            for k in range(i+1,7):
                A[j][k]=(A[j][k]-c*A[i][k])%p
    return z%p
def audit(mode):
    raw=Path(__file__).with_name(mode+'-value-polynomial.txt').read_text().splitlines()
    coeff=[[] for _ in range(8)]
    for line in raw:
        i,j,c=map(int,line.split())
        coeff[j].extend([0]*(i+1-len(coeff[j])))
        coeff[j][i]=c%p
    product=1; n=0
    # Sample more arguments than the largest displayed coefficient degree.
    for a in count(2):
        A=ev(K7,a); B=ev(K8,a)
        if not A or not ev(coeff[7],a):continue
        F=mod([A*u-B*v for u,v in zip(K8,K7+[0])])
        # synthetic division deflates the known root a
        Q=[F[-1]]
        for i in range(7,0,-1):
            Q.insert(0,(F[i]+a*Q[0])%p)
        assert (F[0]+a*Q[0])%p==0
        unit=pow(Q[-1],-1,p); q=mod([c*unit for c in Q])
        if mode=='row':
            # Coefficients of integral_0^a divided difference for XF, scaled by L/a^3.
            Z=[0]+F; S=[0]*9
            for k,c in enumerate(Z):
                for j in range(k):
                    S[j]=(S[j]+c*(scale//(k-j))*pow(a,k-j,p))%p
            S=mod([c*pow(a,-3,p) for c in S])
            J=[1]
        else:
            # L/v * integral_0^v X Q(X) dX ; denominator J7(v).
            S=[0]+mod([c*(scale//(i+2)) for i,c in enumerate(Q)])
            J=K7
        S,J=mat(S,q),mat(J,q); den=det(J)
        if not den:continue
        h=[ev(v,a) for v in coeff]
        for t in range(8):
            val=det([[(t*x-y)%p for x,y in zip(xr,yr)] for xr,yr in zip(J,S)])
            assert (val*h[-1]-den*ev(h,t))%p==0
        product=product*h[-1]%p; n+=1
        if n==115:break
    print(mode, '115 arguments x 8 values checked; leading product',product)
if __name__=='__main__':
    audit('row');audit('col')
