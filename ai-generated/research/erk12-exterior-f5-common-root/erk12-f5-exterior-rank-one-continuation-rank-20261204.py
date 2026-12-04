
#!/usr/bin/env python3
"""Certified rank-one F5 signed core at an exterior second honest clock."""
from functools import lru_cache
from math import prod
from itertools import combinations_with_replacement
import mpmath as mp
from fractions import Fraction
mp.mp.dps=110;mp.iv.dps=145
C=mp.mp
DIM=0
def scalar(x):
    r=Fraction(x)
    return C.mpf(r.numerator)/r.denominator
def real(x):
    return Jet(scalar(x)) if DIM else scalar(x)
def zero(): return real(0)
def one(): return real(1)
class Jet:
    __slots__=('v','d')
    def __init__(self,v,d=None):self.v=v;self.d=(scalar(0),)*DIM if d is None else d
    def __add__(self,b):
        if isinstance(b,Jet):return Jet(self.v+b.v,tuple(x+y for x,y in zip(self.d,b.d)))
        return Jet(self.v+b,self.d)
    __radd__=__add__
    def __neg__(self): return Jet(-self.v,tuple(-u for u in self.d))
    def __sub__(self,b):return self+-b
    def __rsub__(self,b):return -self+b
    def __mul__(self,b):
        if isinstance(b,Jet):return Jet(self.v*b.v,tuple(x*b.v+self.v*y for x,y in zip(self.d,b.d)))
        return Jet(self.v*b,tuple(u*b for u in self.d))
    __rmul__=__mul__
    def __truediv__(self,b):
        if isinstance(b,Jet):
            q=self.v/b.v
            return Jet(q,tuple((u-q*v)/b.v for u,v in zip(self.d,b.d)))
        return Jet(self.v/b,tuple(u/b for u in self.d))
    def __rtruediv__(self,b):return Jet(b)/self
    def __pow__(self,n):
        if n==0:return Jet(scalar(1))
        return Jet(self.v**n,tuple(n*self.v**(n-1)*u for u in self.d))
def val(x):return x.v if isinstance(x,Jet) else x
def deriv(x,j):return x.d[j] if isinstance(x,Jet) else scalar(0)
def exactzero(v):return v==0
def cmid(z):return float(C.mpf(z).mid) if C is mp.iv else float(z)
def nonzero(x):
    x=val(x)
    return 0 not in C.mpf(x) if C is mp.iv else x!=0
def gauss(A):
    M=[list(row) for row in A];d=len(M);P=list(range(d))
    for i in range(d):
        j=max(range(i,d),key=lambda j:abs(cmid(M[j][i])))
        M[i],M[j]=M[j],M[i];P[i],P[j]=P[j],P[i]
        assert nonzero(M[i][i]),(i,M[i][i])
        for j in range(i+1,d):
            if exactzero(M[j][i]):continue
            q=M[j][i]/M[i][i];M[j][i]=q
            for k in range(i+1,d):
                if not exactzero(M[i][k]):M[j][k]-=q*M[i][k]
    return M,P
def tri(LU,b):
    M,P=LU;n=len(M)
    x=[b[j]for j in P]
    for i in range(n):
        x[i]-=sum(M[i][j]*x[j]for j in range(i)if not exactzero(M[i][j]))
    for i in range(n-1,-1,-1):
        x[i]=(x[i]-sum(M[i][j]*x[j]for j in range(i+1,n)if not exactzero(M[i][j])))/M[i][i]
    return x
def linsolve(A,b):
    lu=gauss([[val(a)for a in row]for row in A])
    x=tri(lu,list(map(val,b)))
    if not DIM:return x
    J=[]
    for k in range(DIM):
        rhs=[deriv(s,k)-sum(deriv(a,k)*y for a,y in zip(row,x)if isinstance(a,Jet))for row,s in zip(A,b)]
        J.append(tri(lu,rhs))
    return [Jet(t,tuple(a[i]for a in J))for i,t in enumerate(x)]
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def Kp(s):return s*(s-1)
def pol(nodes):
    p=[one()]
    for t in nodes:
        z=[zero()]*(len(p)+1)
        for j,y in enumerate(p):z[j]-=t*y;z[j+1]+=y
        p=z
    return p
def integ(nodes):return sum(s/(j+1)for j,s in enumerate(pol(nodes)))

N=13;IJ=[(i,j)for i in range(N)for j in range(i)]
E=[1]+[0]*(N-1)
def core(a,cl,g,mode=0):
    T=[a,*cl,zero()];t,z,v=T[-4:-1];b0=2*a*v/3;eta=v/(3*v-2*z)
    U=T[1:-1];labels=[zero(),one(),*U]
    la0=[integ(labels[:j]+labels[j+1:])/prod(y-u for k,u in enumerate(labels)if k!=j) for j,y in enumerate(labels)]
    la=[zero(),*la0[2:],real('1/8')];K=list(map(Kp,T));Q=[k*k for k in K];H0=[2*k*(2*u-1)for k,u in zip(K,T)]
    L=[zero()]+[1/(Kp(u)*prod(u-w for j,w in enumerate(U)if j!=i))for i,u in enumerate(U)]+[zero()]
    rr=la[-3]*(z*z/2-a*z);ss=la[-3]*(z**3/3-b0*z);yy=3*(ss-b0*rr/a)/v**2;ww=((v-a)*yy-rr)/a
    p0=(la[-3]*z-yy-ww)/L[-3];p1=la[-2]*v*v/(2*a*L[-2])
    N0=[l*(p0*(v-u)+p1*(u-z))/(v-z)for l,u in zip(L,T)]
    N1=[l*(u-z)*(u-v)for l,u in zip(L,T)]
    A=[[u**j for u in T[-3:]]for j in range(3)]
    target=(1,a,b0);rhs=[la[-4]*t**(j+1)/(j+1)-target[j]*N0[-4]for j in range(3)]
    t0=linsolve(A,rhs);t1=linsolve(A,[-c*N1[-4]for c in target]);Rat=[N0[i]/la[i]for i in range(N-3,N)]
    x=-(dot(Rat,t0)-eta*(t-v)*N0[-4])/(dot(Rat,t1)-eta*(t-v)*N1[-4])
    g0=g[1]/2+((p0*v-p1*z)/(v-z)+x*z*v)/(z*v*t)
    nu=[p+x*q+q*(u-t)*(g0+g[1]*(u-real('1/2')))for p,q,u in zip(N0,N1,T)]
    NN=[eta*(s-v)*w for s,w in zip(T,nu)]
    Z=T[-5:-1];D=[]
    for j in range(N-5,N-1):
        q=T[j];J=range(j+1,N)
        A=[[T[i]**k for i in J]for k in range(min(3,len(J)))]
        r=[la[j]*q**(k+1)/(k+1)-nu[j]*target[k]for k in range(min(3,len(J)))]
        if len(J)==4:A.append([nu[i]/la[i]for i in J]);r.append(NN[j])
        w=linsolve(A,r)
        D.append((sum(T[i]**3*y for i,y in zip(J,w))-la[j]*q**4/4)/L[j])
    cubic0=sum(s*prod(-u/(z-u)for j,u in enumerate(Z)if i!=j)for i,(z,s)in enumerate(zip(Z,D)))
    g2=g[3]/2-cubic0/prod(Z)
    D3=[l*(sum(s*prod((u-x)/(z-x)for j,x in enumerate(Z)if i!=j)for i,(z,s)in enumerate(zip(Z,D)))
                +prod(u-t for t in Z)*(g2+g[3]*(u-real('1/2'))))for l,u in zip(L,T)]
    H=[H0]+[[k*prod(u-x for x in T[:j])for u,k in zip(T,K)]for j in range(1,4)]
    alpha=(T[0]-T[1])*H0[0]+Q[0]
    H50=[T[i]*H0[i]+Q[i]-alpha*E[i]for i in range(N)]
    M=[];rhs=[];tags=[]
    def push(f,x,z):
        M.append([f(i,j)for i,j in IJ]);rhs.append(x);tags.append(z)
    for j in range(N-1):
        for k in range(min(N-1-j,3)):
            push(lambda i,j0:T[i]**k if j0==j else 0,la[j]*T[j]**(k+1)/(k+1)-target[k]*nu[j],('p',j,k))
        if j<=N-5:push(lambda i,j0:nu[i]/la[i] if j0==j else 0,NN[j],('N',j))
        if j<N-5:push(lambda i,j0:T[i]**3 if j0==j else 0,la[j]*T[j]**4/4+D3[j],('D3',j))
    for i in range(1,8):push(lambda i0,j:H0[j]if i0==i else 0,-la[i]*Q[i],('H4',i))
    for i in range(2,5):push(lambda i0,j:H50[j]if i0==i else 0,-la[i]*T[i]*Q[i],('H50',i))
    for j,h in enumerate([E]+H[1:3]):
        push(lambda i,k:T[i]*nu[i]*h[k]/la[i],0,('nuTB',j))
        push(lambda i,k:D3[i]*h[k]/la[i],0,('D3B',j))
        push(lambda i,k:T[i]**4*h[k],sum(w*t**5*y/5 for w,t,y in zip(la,T,h)),('D4',j))
    for j,h in enumerate([E,K]):
        push(lambda i,k:T[i]**5*h[k],sum(w*t**6*y/6 for w,t,y in zip(la,T,h)),('D5',j))
    if mode:
        h=H[3]
        push(lambda i,j:T[i]*nu[i]*h[j]/la[i],0,('nuTB6',))
        push(lambda i,j:D3[i]*h[j]/la[i],0,('D3B6',))
        push(lambda i,j:T[i]**4*h[j],sum(x*u**5*g/5 for x,u,g in zip(la,T,h)),('D4g6',))
        push(lambda i,j:T[i]**2*nu[i]*E[j]/la[i],0,('nuT2B',0))
    J=[-u**3/3+u*u/2-real('1/6')for u in T]
    κ=K[0]+J[1]*H0[0]/Q[1]
    HK=[k-κ*j for k,j in zip(K,E)]
    push(lambda i,j:HK[j]if i==3 else 0,la[3]*J[3],('rank-one',3))
    return locals()

# Rational generic-rank reference at the printed centre mesh, not a rank claim
# about every possible mesh or the real algebraic root.
from types import SimpleNamespace
C=SimpleNamespace(mpf=Fraction)
a=real('6/25');b=real('.34602');x=-b/(2*(1+b))
cl=[b,x,*map(real,['.93','.51','.67','.85','.76','.05','.15','.36','.25'])]
d=core(a,cl,[zero()]*4,1)
M,rhs,tags=d['M'],d['rhs'],d['tags']
T,la,nu,R3,J=(d[k]for k in ('T','la','nu','D3','J'))
def push(f,x,t):
    M.append([f(i,j)for i,j in IJ]);rhs.append(x);tags.append(t)
push(lambda i,j:T[i]*R3[i]*E[j]/la[i],zero(),('D3TB',0))
push(lambda i,j:T[i]**4*J[j],sum(w*t**5*z/5 for w,t,z in zip(la,T,J)),('D4J',))
push(lambda i,j:T[i]*nu[i]*J[j]/la[i],zero(),('nuTBJ',))
push(lambda i,j:R3[i]*J[j]/la[i],zero(),('D3BJ',))
sel=[i for i,t in enumerate(tags)if t[0]not in ('nuT2B','D3TB','D3BJ')]
comp=[i for i in range(len(IJ))if i!=31]
assert len(sel)==len(comp)==77
A=[[M[i][j]for j in comp]for i in sel]
z=linsolve(A,[-M[i][31]for i in sel])
h=[zero()]*len(IJ);h[31]=one()
for j,w in zip(comp,z):h[j]=w
assert all(dot(r,h)==0 for r in M)
wp=[zero()]*len(IJ)
for j,w in zip(comp,linsolve(A,[rhs[i]for i in sel])):wp[j]=w
missing=[t for r,b,t in zip(M,rhs,tags)if dot(r,wp)!=b]
assert missing==[('nuT2B',0),('D3TB',0),('D3BJ',)]
print('Exact rational rank 77 of 80 with one null direction; three missing consistency tags are distinct.')
