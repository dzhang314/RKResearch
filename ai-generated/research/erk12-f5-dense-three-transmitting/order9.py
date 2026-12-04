#!/usr/bin/env python3
"""Exact rational F5+14 order-nine witness and blocked-terminal replay."""

import sympy as S
from functools import lru_cache
F=S.Rational
X=S.symbols('X')
A0=S.Matrix([[0]*5,[F(1,2),0,0,0,0],[0,F(1,2),0,0,0],[0,0,1,0,0],[F(1,6),F(1,3),F(1,3),F(1,6),0]])
D0=S.Matrix([[1,0,0,0,0],[-3,2,2,1,-2],[2,-2,-2,-1,3]])
@lru_cache(None)
def n(t):return 1+sum(map(n,t))
@lru_cache(None)
def trees(k):
    if k==1:return [()]
    prior=[v for j in range(1,k)for v in trees(j)]
    def rec(i,r):
        if r==0:yield ()
        for j in range(i,len(prior)):
            t=prior[j];a=n(t)
            if a>r:break
            for tail in rec(j,r-a):yield (t,)+tail
    return list(rec(0,k-1))
@lru_cache(None)
def exact_profile(t):
    u=S.ones(5,1)
    for v in t:u=u.multiply_elementwise(n(v)*A0*exact_profile(v))
    return u
def h(t):return S.expand(X**(n(t)-1)-(S.Matrix([[1,X,X**2]])*D0*exact_profile(t))[0])
all4=[t for j in range(1,4)for t in trees(j)]
assert all(h(t)==0 for t in all4)

assert D0[0,:]==S.eye(5)[0,:] and sum([D0[i,:]for i in range(3)],S.zeros(1,5))==S.eye(5)[4,:]
assert sum([D0[i,:]/(i+1)for i in range(3)],S.zeros(1,5))==A0[4,:]
assert all(exact_profile(t)[4]==1 for j in range(1,6)for t in trees(j))

from math import prod
F=S.Rational
N=13
PAT=[(i,j) for i in range(N) for j in range(i)]
def vdot(x,y):return sum(a*b for a,b in zip(x,y))
def kp(t):return t*(t-1)
def qp(t):return kp(t)**2
def qd(t):return 2*kp(t)*(2*t-1)
def poly(nodes):
    p=[1]
    for c in nodes:
        v=[0]*(len(p)+1)
        for j,z in enumerate(p):v[j]-=c*z;v[j+1]+=z
        p=v
    return p
def moment(pol,j=0,one=1):
    return sum(one*c/(i+j+1) for i,c in enumerate(pol))
def dense(w,zero=0):
    B=[[zero]*N for _ in range(N)]
    for (i,j),x in zip(PAT,w):B[i][j]=x
    return B

def modpiv(M,p=1000003):
    def mod(x):
        z=F(x);return int(z.p)*pow(int(z.q),-1,p)%p
    m=[list(map(mod,row))for row in M];I=list(range(len(m)));R=[];C=[]
    for k in range(len(m[0])):
        i=next((i for i in range(len(R),len(m))if m[i][k]),None)
        if i is None:continue
        r=len(R);m[i],m[r]=m[r],m[i];I[i],I[r]=I[r],I[i]
        c=pow(m[r][k],-1,p);m[r]=[z*c%p for z in m[r]]
        for i in range(r+1,len(m)):
            c=m[i][k]
            if c:m[i]=[(x-c*z)%p for x,z in zip(m[i],m[r])]
        R.append(I[r]);C.append(k)
    return R,C
def exact_linear(M,rhs,frees=None):
    from sympy.polys.matrices import DomainMatrix
    R,C=modpiv(M)
    cc=[j for j in range(len(M[0])) if j not in C]
    x=[F(0)]*len(M[0])
    for j,z in zip(cc,([F(0)]*len(cc) if frees is None else frees)):x[j]=z
    Sq=S.Matrix([[M[i][j]for j in C]for i in R])
    rr=S.Matrix([rhs[i]-sum(M[i][j]*x[j]for j in cc)for i in R])
    A=DomainMatrix.from_Matrix(Sq);B=DomainMatrix.from_Matrix(rr)
    num,den=A.solve_den(B);dv=A.domain.to_sympy(den)
    for j,z in zip(C,num.to_Matrix()):x[j]=z/dv
    res=[vdot(r,x)-y for r,y in zip(M,rhs)]
    return x,res,R,C



def init(a,cl,x=0,frac=None):
 one=a*0+1;zero=a*0;frac=one/8 if frac is None else frac
 T=[a]+list(cl)+[zero];assert len(T)==N
 z,v=T[-3:-1];b0=2*a*v/3
 U=T[1:-1]
 nodes=[zero,one]+U
 vv=[moment(poly(nodes[:i]+nodes[i+1:]),one=one)/prod(t-s for j,s in enumerate(nodes)if i!=j)for i,t in enumerate(nodes)]
 la=[zero]+vv[2:]+[frac];head=[vv[1],vv[0]-frac]
 L=[zero]+[one/(kp(t)*prod(t-s for j,s in enumerate(U)if i!=j))for i,t in enumerate(U)]+[zero]
 def nvlast(j):
    r=la[j]*(T[j]**2/2-a*T[j]);s=la[j]*(T[j]**3/3-b0*T[j])
    y=3*(s-b0*r/a)/v**2;w=((v-a)*y-r)/a
    return la[j]*T[j]-y-w
 p0=nvlast(N-3)/L[-3];p1=la[-2]*v*v/(2*a*L[-2])
 p=lambda t:(p0*(v-t)+p1*(t-z))/(v-z)+x*(t-z)*(t-v)
 nu=[l*p(t)for l,t in zip(L,T)]
 H=[list(map(qd,T))]
 for k in range(1,4):H.append([kp(t)*prod(t-s for s in T[:k])for t in T])
 e=[one]+[zero]*(N-1)
 return locals()
def linear5(a,cl,x=0,extra=False):
 d=init(a,cl,x)
 T,la,nu,H,e,a,b0,zero=(d[k]for k in ("T","la","nu","H","e","a","b0","zero"))
 M=[];rhs=[];tags=[]
 def row(f,r,t):
    M.append([f(i,j)for i,j in PAT]);rhs.append(r);tags.append(t)
 for j in range(N-1):
    for k in range(3 if j<N-3 else (2 if j==N-3 else 1)):
        c=[la[j]*T[j]-nu[j],la[j]*T[j]**2/2-a*nu[j],la[j]*T[j]**3/3-b0*nu[j]][k]
        row(lambda i,q:T[i]**k if q==j else zero,c,("pure",j,k))
 for i in range(1,N-2):
    row(lambda k,j:H[0][j]if k==i else zero,-la[i]*qp(T[i]),("honest",i))
 for k,h in enumerate([e]+H[1:3]):
    row(lambda i,j:nu[i]*h[j]/la[i],zero,("NB",k))
    row(lambda i,j:T[i]**3*h[j],sum(w*t**4*y/4 for w,t,y in zip(la,T,h)),("D3",k))
 return M,rhs,tags,d
def points():
 a=F(1,4);cl=list(map(F,["7/100","17/100","29/100","37/100","44/100","53/100","61/100","69/100","78/100","86/100","23/25"]))
 return a,cl

def table(W,d):
 a,T,la,head,nu=(d[k]for k in ("a","T","la","head","nu"))
 B=[W[0]]+[[v/la[i]for v in W[i]]for i in range(1,N)]
 DD=[[sum(D0[k,j]*(1-t)**k for k in range(3))for j in range(5)]for t in T]
 II=[[sum(D0[k,j]*(1-t)**(k+1)/(k+1)for k in range(3))for j in range(5)]for t in T]
 ids=list(range(5,17))+[18]
 A=[[F(0)]*19 for _ in range(19)]
 for i in range(5):
    for j in range(i):A[i][j]=A0[i,j]
 for i in range(N):
    row=A[ids[i]]
    for j in range(5):row[j]=II[i][j]-sum(B[i][k]*DD[k][j]for k in range(i))
    for j in range(i):row[ids[j]]=B[i][j]
 for j in range(5):A[17][j]=II[0][j]+sum(nu[k]*DD[k][j]for k in range(N))
 for j in range(N-1):A[17][ids[j]]=-nu[j]
 s=-a/la[-1]
 A[18][17]=s;A[18][5]-=s
 score=[head[0]]+[F(0)]*3+[head[1],F(1)]+la[1:-1]+[F(-1),la[-1]]
 return A,score,B
def check():
 a,cl=points();M,b,t,d=linear5(a,cl,F(0))
 W,res,R,C=exact_linear(M,b)
 assert len(R)==48 and not any(res)
 A,w,B=table(dense(W),d)
 T,la,nu,H,e=(d[k]for k in ("T","la","nu","H","e"))
 assert all(t for t in la[1:]+d["head"])and B[1][0]
 assert all(A[i][j]==0 for i in range(19)for j in range(i,19))
 c=list(map(sum,A))
 assert c==list(map(sum,A0.tolist()))+[1-t for t in T[:-1]]+[1-a,1]
 assert all(vdot(w,[t**j for t in c])==F(1,j+1)for j in range(13))
 assert all(vdot(B[i],H[0])==-qp(T[i])for i in range(1,N))
 N0=[sum(nu[i]*B[i][j]for i in range(N))for j in range(N)]
 assert all(vdot(N0,h)==0 for h in [e]+H[:3])
 @lru_cache(None)
 def actual(t):
    s=[F(1)]*19
    for child in t:
        u=actual(child);k=n(child)
        s=[s[i]*k*sum(A[i][j]*u[j]for j in range(i))for i in range(19)]
    return s
 s=actual((trees(4)[0],))
 assert s[5]==s[17] and s[5]!=(1-a)**4
 assert actual(((trees(4)[0],),))[6]!=(1-T[1])**5
 k0=0;trans=None
 for k in range(1,10):
    for t in trees(k):
        v=actual(t)
        assert vdot(w,v)==F(1,k),(k,t)
        if k<=7:assert v[17]==v[5]
        if k==8 and v[17]!=v[5] and trans is None:trans=(t,v[17]-v[5])
        k0+=1
 assert k0==486 and trans
 next_bad=next(((t,vdot(w,actual(t))-F(1,10))for t in trees(10)if vdot(w,actual(t))!=F(1,10)),None)
 assert next_bad
 bl=[r[:]for r in A];bl[18][5]+=bl[18][17];bl[18][17]=F(0)
 @lru_cache(None)
 def blocked(t):
    s=[F(1)]*19
    for child in t:
        u=blocked(child);k=n(child)
        s=[s[i]*k*sum(bl[i][j]*u[j]for j in range(i))for i in range(19)]
    return s
 t,delta=trans
 assert vdot(w,blocked((t,)))==8*a*delta+F(1,9)
 print("All",k0,"original weights through nine; degree-12 scalar quadrature exact.")
 print("First original mirror difference at grade eight:",S.N(delta,15),"blocked unary",S.N(8*a*delta,15))
 print("Original non-scalar size-ten residual",S.N(next_bad[1],15),flush=True)
if __name__=="__main__":check()
