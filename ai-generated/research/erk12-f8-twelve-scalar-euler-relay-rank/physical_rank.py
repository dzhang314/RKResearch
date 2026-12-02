"""Literal fixed-mesh equations for the F8 + twelve-scalar Euler relay. No numerical ranks."""
from sympy import QQ, Rational as Q, Matrix
from sympy.polys.matrices import DomainMatrix
from itertools import combinations
from math import prod

def mul(f,g):
    z=[Q(0)]*(len(f)+len(g)-1)
    for i,a in enumerate(f):
        for j,b in enumerate(g): z[i+j]+=a*b
    return z

def nodal(ys):
    ans=[Q(1)]
    for r in ys:ans=mul(ans,[-r,Q(1)])
    return ans

def scalar(T):
    v=[0,1,*T];lam=[]
    for i,c in enumerate(v):
        P=nodal(v[:i]+v[i+1:])
        lam.append(sum(x/Q(j+1)for j,x in enumerate(P))/prod(c-t for j,t in enumerate(v)if i!=j))
    for j in range(12):
        assert sum(a*(y**j if j else 1)for a,y in zip(lam,v))==1/Q(j+1)
    g=[lam[i+2]*c*(c-1)*prod(c-t for j,t in enumerate(T)if i!=j)for i,c in enumerate(T)]
    return lam[2:],g

def forward(b,X):
    K=lambda x:x*(x-1)
    a=(24-45*b+20*b*b)/(30*(1-b)**2)
    v=2*a/b; o=v**3*(3*v*v-15*v+20)/16
    return [[K(x)*(x-a)*(x-b)for x in X],
            [x*K(x)*(x-a)*(x-b)for x in X],
            [K(x)*(K(a)*(x-a)-o*K(b)*(x-b))for x in X]]

def features(T,k):
    lam,g=scalar(T)
    y=[c/T[0]for c in T]
    h=[-g[0]*(1+k*(x-1))/(2*w)for x,w in zip(y,g)]
    V=[[x**j for x in y]for j in range(1,5)]+[[x**j*z for x,z in zip(y,h)]for j in range(3)]
    T5=[[x**5 for x in y],[x**3*z for x,z in zip(y,h)]]
    return y,h,lam,g,V,T5

def system(T,k,b):
    y,h,lam,g,V,high=features(T,k)
    M=[]; RHS=[]
    widths=[0]+[i*(i+1)//2 for i in range(1,11)]
    def blank():return [Q(0)]*67
    for i in range(1,11):
        ii=i if i<10 else 0
        t=y[ii];H=h[ii]
        for j,row in enumerate(V):
            r=blank()
            r[widths[i-1]:widths[i]]=row[:i]
            if j<4:
                ans=t**(j+2)/(j+2)+2*H/(j+2)
                if j:
                    a=55+(j-1)*j//2
                    for k in range(j):r[a+k]=-H*(t-1)*t**k
            else:
                j-=4
                ans=Q(0); a=61+j*(j+1)//2
                for k in range(j+1):r[a+k]=-H*(t-1)*t**k
            M.append(r);RHS.append(ans)
    X=[1-c for c in T]
    fun=forward(b,X)
    for l in fun:
        for j,row in enumerate(high):
            r=blank()
            for i in range(1,11):
                ii=i if i<10 else 0
                r[widths[i-1]:widths[i]]=[l[ii]*lam[ii]*v for v in row[:i]]
            ans=sum(x*a*v**6/6 for x,a,v in zip(l,lam,y)) if not j else 0
            M.append(r);RHS.append(ans)
    return M,RHS,(y,h,lam,g,V,high,fun,widths)

def rr(A):
    return DomainMatrix.from_Matrix(Matrix(A)).convert_to(QQ).rank()

def main():
    T=list(map(Q,['1/8','3/10','4/5','21/73','6/7','9/13','2/5','7/10','5/8','2/19']))
    assert len(set(T))==10 and 0 not in T and 1 not in T
    M,rho,D=system(T,Q(1,5),Q(3,4))
    y,h,lam,g,A,B,F,Z=D
    assert all(lam) and all(g) and all(h)
    ranklo=rr(A); rankhi=rr(A+B)
    print('live signed 12-node exact quadrature; original V4/V5 ranks',ranklo,rankhi)
    assert all(rr([z[:i] for z in A])==i for i in range(1,8))
    print('all seven early actual nonorigin V4 frames are column-full')
    print('strict late actual nonorigin V4/V5 ranks:',
          [(p,rr([z[:p]for z in A]),rr([z[:p]for z in A+B]))for p in (8,9,10)])
    for cut in (7,14,21,28,35,42,70,76):
        A1=[row for row in M[:cut]]
        print('literal rank/augmented rank',cut,rr(A1),rr([r+[v]for r,v in zip(A1,rho)]),flush=True)
    fk=rr([[q[j]for j in (0,8,9)]for q in F])
    print('live canonical evaluations at a/w/r, rank',fk)
    lowrank=rr(M[:-6]); full=rr(M)
    assert (ranklo,rankhi,lowrank,full,fk)==(7,9,61,66,3)
if __name__=='__main__':main()
