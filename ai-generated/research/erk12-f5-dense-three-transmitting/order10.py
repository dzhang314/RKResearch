#!/usr/bin/env python3
"""Exact rational F5+14 order-ten witness with rank-two N and original mixed-root replay."""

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

def tail_taps(d,j):
 T,la,nu,a,v,b0=(d[k]for k in ("T","la","nu","a","v","b0"))
 rhs=[la[j]*T[j]-nu[j],la[j]*T[j]**2/2-a*nu[j],la[j]*T[j]**3/3-b0*nu[j]]
 inds=list(range(j+1,N))
 K=S.Matrix([[T[i]**k for i in inds]for k in range(min(len(inds),3))])
 return list(K.inv()*S.Matrix(rhs[:K.rows]))
def ranktwo5(a,cl):
 T0=init(a,cl,F(0))
 v,z,t=T0["T"][-2],T0["T"][-3],T0["T"][-4]
 eta=v/(3*v-2*z)
 def gate(par):
    d=init(a,cl,par);nu=d["nu"];la=d["la"]
    j=N-4
    return sum(nu[i]*x/la[i]for i,x in enumerate(tail_taps(d,j),j+1))-eta*(t-v)*nu[j]
 r=gate(F(0));s=gate(F(1))-r
 assert s
 x=-r/s
 d=init(a,cl,x)
 assert gate(x)==0
 print("Actual late N cofactor pins",x,eta,flush=True)
 T,la,nu,b0,L,H,e,zero=(d[k]for k in ("T","la","nu","b0","L","H","e","zero"))
 N0=[eta*(t-v)*z for t,z in zip(T,nu)]
 j=N-5
 J=list(range(j+1,N))
 W=S.Matrix([[T[i]**k for i in J]for k in range(3)]+[[nu[i]/la[i]for i in J]])
 bb=S.Matrix([la[j]*T[j]-nu[j],la[j]*T[j]**2/2-a*nu[j],la[j]*T[j]**3/3-b0*nu[j],N0[j]])
 assert W.det()!=0
 ws=list(W.inv()*bb)
 Z=T[j:-1]
 D3=[]
 for i in range(j,N-1):
    w=ws if i==j else tail_taps(d,i)
    v0=sum(T[k]**3*c for k,c in enumerate(w,i+1))-la[i]*T[i]**4/4
    D3.append(v0/L[i])
 def pv(t):
    return sum(p*prod((t-z)/(y-z)for z in Z if z!=y)for y,p in zip(Z,D3))
 R3=[l*pv(t)for l,t in zip(L,T)]
 M=[];rhs=[];tags=[]
 def row(f,r,t):
    M.append([f(i,j)for i,j in PAT]);rhs.append(r);tags.append(t)
 for j in range(N-1):
    rows=[la[j]*T[j]-nu[j],la[j]*T[j]**2/2-a*nu[j],la[j]*T[j]**3/3-b0*nu[j]]
    for k,vv in enumerate(rows[:min(N-1-j,3)]):
        row(lambda i,k0:T[i]**k if k0==j else zero,vv,("pure",j,k))
    if j<=N-5:
        row(lambda i,k:nu[i]/la[i]if k==j else zero,N0[j],("N",j))
    if j<N-5:
        row(lambda i,k:T[i]**3 if k==j else zero,la[j]*T[j]**4/4+R3[j],("D3",j))
 for i in range(1,N-2):
    row(lambda k,j:H[0][j]if k==i else zero,-la[i]*qp(T[i]),("honest",i))
 for k,h in enumerate([e]+H[1:3]):
    row(lambda i,j:T[i]*nu[i]*h[j]/la[i],zero,("nuTB",k))
    row(lambda i,j:R3[i]*h[j]/la[i],zero,("D3B",k))
    row(lambda i,j:T[i]**4*h[j],sum(w*t**5*y/5 for w,t,y in zip(la,T,h)),("D4",k))
 d.update(N0=N0,R3=R3,eta=eta,det=W.det())
 return M,rhs,tags,d

def verify():
 a,cl=points();M,rhs,t,d=ranktwo5(a,cl)
 W,res,R,C=exact_linear(M,rhs);assert len(R)==66 and not any(res)
 A,w,BB=table(dense(W),d)
 T,la,head,eta,nu,R3,N0,H,e=(d[z]for z in ("T","la","head","eta","nu","R3","N0","H","e"))
 assert all(head) and all(la[1:]) and BB[1][0]
 assert all(A[i][j]==0 for i in range(19)for j in range(i,19))
 c=list(map(sum,A))
 assert c==list(map(sum,A0.tolist()))+[1-t for t in T[:-1]]+[1-a,1]
 assert all(vdot(w,[t**j for t in c])==F(1,j+1)for j in range(13))
 assert all(vdot(row,H[0])==-qp(t)for row,t in zip(BB[1:],T[1:]))
 def left(row):return [sum(row[i]*BB[i][j]for i in range(N))for j in range(N)]
 assert left(nu)==N0
 assert all(vdot(v,h)==0 for v in [left(N0),left(R3),left([t*x for t,x in zip(T,nu)])]for h in [e]+H[:3])
 Q3=[sum(T[i]**3*W[PAT.index((i,j))]for i in range(j+1,N))for j in range(N)]
 assert all(x-y*t**4/4==z for x,y,t,z in zip(Q3,la,T,R3))
 @lru_cache(None)
 def actual(t):
    v=[F(1)]*19
    for ch in t:
        z=actual(ch);k=n(ch)
        v=[v[i]*k*sum(A[i][j]*z[j]for j in range(i))for i in range(19)]
    return v
 t0=trees(4)[0]
 p=actual((t0,));assert p[5]==p[17] and p[5]!=(1-a)**4
 assert actual(((t0,),))[6]!=(1-T[1])**5
 ct=0;trans=None
 for k in range(1,11):
    for t in trees(k):
        z=actual(t);assert vdot(w,z)==F(1,k),(k,t)
        if k<=8:assert z[17]==z[5]
        if k==9 and trans is None and z[17]!=z[5]:trans=(t,z[17]-z[5])
        ct+=1
 assert ct==1205 and trans is not None
 ch=()
 for _ in range(10):ch=(ch,)
 for tag,tlist in [("chain",[ch]),
                   ("size-five mixed root",[(u,v)for i,u in enumerate(trees(5))for v in trees(5)[i:]]),
                   ("first size-eleven",trees(11))]:
   bad=next(((t,vdot(w,actual(t))-F(1,11))for t in tlist if vdot(w,actual(t))!=F(1,11)),None)
   if bad:print(tag,S.N(bad[1],16),flush=True)
 assert any(vdot(w,actual((u,v)))!=F(1,11)for u in trees(5)for v in trees(5))
 t,diff=trans
 A2=[r[:]for r in A];A2[-1][5]+=A2[-1][17];A2[-1][17]=F(0)
 @lru_cache(None)
 def blocked(t):
    y=[F(1)]*19
    for ch in t:
        z=blocked(ch);k=n(ch)
        y=[y[i]*k*sum(A2[i][j]*z[j]for j in range(i))for i in range(19)]
    return y
 assert vdot(w,blocked((t,)))==F(1,10)+a*9*diff
 print("All",ct,"original rooted weights through ten; scalar degree twelve exact.")
 print("First original mirror difference at grade nine:",S.N(diff,15),"blocked unary",S.N(a*9*diff,15),flush=True)
if __name__=="__main__":verify()
