#!/usr/bin/env python3
"""Exact strict order-ten staggered two-mirror tableau, with blocked-transfer original replays."""

import sympy as S
from functools import lru_cache
from math import prod
F=S.Rational
N=10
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


def data(a,b,hs,y=0,z=0,frac=None):
    assert len(hs)==5
    one=a*0+1;zero=a*0
    if frac is None:frac=one/8
    v=2*a/3
    p=poly([zero,one,*hs,v]);f=moment(p,0,one);d=moment(p,1,one)/f
    T=[a,b]+list(hs)+[d,v,zero]
    assert len(T)==N
    U=T[2:-1];nodes=[zero,one]+U
    scores=[moment(poly(nodes[:i]+nodes[i+1:]),one=one)/prod(t-w for j,w in enumerate(nodes)if i!=j)for i,t in enumerate(nodes)]
    la=[zero,zero]+scores[2:]+[frac]
    head=[scores[1],scores[0]-frac]
    L=[zero,zero]+[one/(kp(t)*prod(t-q for j,q in enumerate(U)if i!=j))for i,t in enumerate(U)]+[zero]
    bf=2*b*v/3
    n0=la[-2]*v*v/(2*b*L[-2])
    Bv=[l*(n0+z*(t-v))for l,t in zip(L,T)]
    j=N-3
    A0=(la[j]*T[j]**2*(v/2-T[j]/3)-(v*b-bf)*Bv[j])/(v*a-a*a)
    x=A0/(L[j]*(T[j]-v))-y*T[j]
    Av=[l*(t-v)*(x+y*t)for l,t in zip(L,T)]
    H=[[qd(t)for t in T],[t*qd(t)+qp(t)for t in T]]
    for k in range(2,5):H.append([kp(t)*prod(t-q for q in T[:k])for t in T])
    ea=[one,zero]+[zero]*(N-2);eb=[zero,one]+[zero]*(N-2)
    return locals()
def model(a,b,hs,y=0,z=0,bextra=True,frac=None):
    p=data(a,b,hs,y,z,frac=frac)
    T,la,Av,Bv,H,v,bf,ea,eb,zero=(p[k]for k in ("T","la","Av","Bv","H","v","bf","ea","eb","zero"))
    M=[];rhs=[];tags=[]
    def row(f,r,tag):
        M.append([f(i,j)for i,j in PAT]);rhs.append(r);tags.append(tag)
    for j in range(N-1):
        for k in range(3 if j<N-3 else (2 if j==N-3 else 1)):
            c=[la[j]*T[j]-Av[j]-Bv[j],la[j]*T[j]**2/2-a*Av[j]-b*Bv[j],
               la[j]*T[j]**3/3-a*a*Av[j]-bf*Bv[j]][k]
            row(lambda i,q:T[i]**k if q==j else zero,c,("pure",j,k))
    for i in range(2,N-2):
        for k in range(2):
            row(lambda u,j:H[k][j]if u==i else zero,-la[i]*qp(T[i])*T[i]**k,("honest",i,k))
    for k,h in enumerate([ea,eb]+H[2:4]):
        row(lambda i,j:T[i]**3*h[j],sum(x*t**4*zz/4 for x,t,zz in zip(la,T,h)),("D3",k))
        if bextra:row(lambda i,j:Bv[i]*h[j]/la[i]if i>1 else zero,zero,("NB",k))
    return M,rhs,tags,p

def paid_family(a,b,hs,z):
    M,r,t,d=model(a,b,hs,F(0),z,False)
    W0,res,R,C=exact_linear(M,r);assert not any(res)
    F0=[j for j in range(len(M[0]))if j not in C]
    M,r,t,d=model(a,b,hs,F(1),z,False)
    W1=exact_linear(M,r)[0]
    A=[W0,[q-p for p,q in zip(W0,W1)]]
    M,r,t,d=model(a,b,hs,F(0),z,False)
    for i in range(len(F0)):
        xx=[F(0)]*len(F0);xx[i]=F(1)
        Wv=exact_linear(M,r,xx)[0]
        A.append([x-y for x,y in zip(Wv,W0)])
    aux,_,tags,_=model(a,b,hs,F(0),z,True)
    A=S.Matrix(A).T
    G=(S.Matrix([x for x,t in zip(aux,tags)if t[0]=="NB"])*A)
    Y=S.symbols('y')
    Q=G[:,2:]
    rhs=-(G[:,0]+Y*G[:,1])
    R,C=modpiv(Q.tolist())
    assert len(R)==3
    k=next(i for i in range(4)if i not in R)
    gate=S.factor(Q[R+[k],C].row_join(rhs[R+[k],:]).det()/Q[R,C].det())

    return gate,Q,rhs,A
def symbolic_gate():
    a,b=F(3,10),F(3,5);hs=list(map(F,["2/25","8/25","11/25","13/20","39/50"]))
    M,r,t,d=model(a,b,hs,F(0),F(0),False)
    u,res,R,C=exact_linear(M,r);assert not any(res)
    f=[i for i in range(len(M[0]))if i not in C]
    A=[u]
    for y,z in [(F(1),F(0)),(F(0),F(1))]:
     M1,r1,t1,d1=model(a,b,hs,y,z,False)
     q=exact_linear(M1,r1)[0]
     A.append([v-w for v,w in zip(q,u)])
    for i in range(len(f)):
     e=[F(0)]*len(f);e[i]=F(1)
     q=exact_linear(M,r,e)[0]
     A.append([v-w for v,w in zip(q,u)])
    A=S.Matrix(A).T
    Y,Z=S.symbols('y z')
    X,_,labs,_=model(a,b,hs,Y,Z,True)
    G=(S.Matrix([r for r,tg in zip(X,labs)if tg[0]=="NB"])*A).applyfunc(S.expand)
    Q=G[:,3:]; rhs=-(G[:,0]+Y*G[:,1]+Z*G[:,2])
    R,C=modpiv(Q.subs(Z,F(1,2000)).tolist())
    i=next(j for j in range(4)if j not in R)
    g=S.cancel(Q[R+[i],C].row_join(rhs[R+[i],:]).det(method="domain-ge")/Q[R,C].det(method="domain-ge"))
    assert S.factor(g-(14513939152965684621000000000*Z+22004973477929060715463)/116732699675725133227500000)==0
    
def packet():
 symbolic_gate()
 a,b=F(3,10),F(3,5);hs=list(map(F,["2/25","8/25","11/25","13/20","39/50"]))
 g0,*_=paid_family(a,b,hs,F(0))
 g1,*_=paid_family(a,b,hs,F(1,2000))
 assert not g0.free_symbols and not g1.free_symbols
 z=-g0/(2000*(g1-g0))
 g,Q,r,A=paid_family(a,b,hs,z)
 assert S.cancel(g)==0
 y=F(0)
 coeff,res,R,C=exact_linear(Q.tolist(),list(r.subs(S.Symbol('y'),y)))
 assert len(R)==3 and not any(res)
 W=list(A*S.Matrix([F(1),y]+coeff))
 V,d,t,D=model(a,b,hs,y,z,True)
 assert all(vdot(row,W)==v for row,v in zip(V,d))
 print("Exact scalar late cofactor",z,"earlier phi",y,flush=True)
 return dense(W),D
X,z=S.symbols("X z")
raw_rows=[[],[F(1,5)],[F(3,40),F(9,40)],[F(44,45),F(-56,15),F(32,9)],
 [F(19372,6561),F(-25360,2187),F(64448,6561),F(-212,729)],
 [F(9017,3168),F(-355,33),F(46732,5247),F(49,176),F(-5103,18656)],
 [F(35,384),0,F(500,1113),F(125,192),F(-2187,6784),F(11,84)]]
A0=S.Matrix([r+[S.S(0)]*(7-len(r))for r in raw_rows])
D0=S.Matrix([
 [1,0,0,0,0,0,0],
 [-F(1337,240),0,F(8432,1113),-F(27,8),-F(2187,4240),F(66,35),0],
 [F(1409,160),0,-F(6432,371),F(287,16),-F(19683,8480),-F(143,35),-3],
 [-F(2033,480),0,F(1552,159),-F(233,16),F(24057,8480),F(11,5),4]])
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
    u=S.ones(7,1)
    for v in t:u=u.multiply_elementwise(n(v)*A0*exact_profile(v))
    return u
def h(t):return S.expand(X**(n(t)-1)-(S.Matrix([[1,X,X**2,X**3]])*D0*exact_profile(t))[0])
all4=[t for j in range(1,5)for t in trees(j)]
assert all(h(t)==0 for t in all4)
assert D0[0,:]==S.eye(7)[0,:] and sum([D0[i,:]for i in range(4)],S.zeros(1,7))==S.eye(7)[6,:]
assert sum([D0[i,:]/(i+1)for i in range(4)],S.zeros(1,7))==A0[6,:]
assert all(exact_profile(t)[6]==1 for j in range(1,7)for t in trees(j))


def actual_tableau(W,D):
    T,la,head,Av,Bv,a,b,v=(D[k]for k in ("T","la","head","Av","Bv","a","b","v"))
    B=[W[0],W[1]]+[[z/la[i]for z in W[i]]for i in range(2,N)]
    Dval=[[sum(D0[k,j]*(1-t)**k for k in range(4))for j in range(7)]for t in T]
    Ival=[[sum(D0[k,j]*(1-t)**(k+1)/(k+1)for k in range(4))for j in range(7)]for t in T]
    ids=list(range(7,15))+[16,18]
    A=[[F(0)]*19 for _ in range(19)]
    for i in range(7):
        for j in range(i):A[i][j]=A0[i,j]
    for i in range(N):
        row=A[ids[i]]
        for j in range(7):row[j]=Ival[i][j]-sum(B[i][k]*Dval[k][j]for k in range(i))
        for j in range(i):row[ids[j]]=B[i][j]
    for mid,slot,nu in [(15,0,Av),(17,1,Bv)]:
        for j in range(7):A[mid][j]=Ival[slot][j]+sum(nu[k]*Dval[k][j]for k in range(N))
        for j in range(N):
            if ids[j]<mid:A[mid][ids[j]]=-nu[j]
            else:assert nu[j]==0
    s1=-a*a/(2*v*la[-2]);s2=(-a-la[-2]*s1)/la[-1];s3=-b/la[-1]
    A[16][15]=s1;A[16][7]-=s1
    A[18][15]=s2;A[18][7]-=s2
    A[18][17]=s3;A[18][8]-=s3
    weights=[head[0]]+[F(0)]*5+[head[1]]+[F(1),F(1)]+la[2:-2]+[-1,la[-2],-1,la[-1]]
    return A,weights,B,ids
def verify():
    W,D=packet()
    A,w,B,ids=actual_tableau(W,D)
    T,la,Av,Bv,a,b,v,H,ea,eb=(D[k]for k in ("T","la","Av","Bv","a","b","v","H","ea","eb"))
    assert all(w[i]for i in (0,6,*range(7,19)))
    assert all(A[i][j]==0 for i in range(19)for j in range(i,19))
    assert all(wr for i,t in enumerate(T)for u in T[:i]for wr in [t-u])
    c=list(map(sum,A))
    assert c==list(map(sum,raw_rows))+[1-t for t in T[:-2]]+[1-a,1-v,1-b,1]
    assert all(vdot(w,[t**j for t in c])==F(1,j+1)for j in range(10))
    assert all(vdot(B[i],H[k])==-qp(T[i])*T[i]**k for i in range(2,N)for k in range(2))
    assert all(vdot(Av,h)==0 for h in [ea,eb]+H[:4]) and all(vdot(Bv,h)==0 for h in [ea,eb]+H)
    nn=[sum(Bv[i]*B[i][j]for i in range(N))for j in range(N)]
    assert all(vdot(nn,h)==0 for h in [ea,eb]+H[:4])
    assert any(t for t in Av) and Bv[-2] and Av[-2]==0
    # Both pure primitive errors are guaranteed by actual rooted child input,
    # not by an evaluation rank at a formal label alone.
    @lru_cache(None)
    def orig(t):
        v=[F(1)]*19
        for child in t:
            s=orig(child);k=n(child)
            v=[v[i]*k*sum(A[i][j]*s[j]for j in range(i))for i in range(19)]
        return v
    coords=[]
    for t in trees(5):
        p=orig((t,))
        assert p[7]==p[15]and p[8]==p[17]
        coords.append([p[7]-(1-a)**5,p[8]-(1-b)**5])
    assert S.Matrix(coords).rank()==2
    ca=None;cb=None;ct=0
    for k in range(1,11):
        for t in trees(k):
            s=orig(t)
            assert vdot(w,s)==F(1,k),(k,t)
            aa=s[15]-s[7];bb=s[17]-s[8]
            if k<=7:assert aa==0
            if k<=8:assert bb==0
            if aa and ca is None:ca=(k,aa,t)
            if bb and cb is None:cb=(k,bb,t)
            ct+=1
    assert ct==1205 and ca and cb
    p=vdot(w,[t**10 for t in c])-F(1,11)
    assert p
    print("Independent H5 primitive directions; exact old/late rough agreement through the paid grades.")
    print("All",ct,"original weights through ten; strict next bush defect",S.N(p,17))
    print("First two mirror differences at grades",ca[0],cb[0],":",S.N(ca[1],12),S.N(cb[1],12))
    for clock,first,rough,mid,locations in [(a,ca,7,15,[16,18]),(b,cb,8,17,[18])]:
        deg,delta,t=first
        alt=[row[:]for row in A]
        for i in locations:
            alt[i][rough]+=alt[i][mid]
            alt[i][mid]=F(0)
        @lru_cache(None)
        def blocked(t):
            u=[F(1)]*19
            for child in t:
                s=blocked(child);k=n(child)
                u=[u[i]*k*sum(alt[i][j]*s[j]for j in range(i))for i in range(19)]
            return u
        change=vdot(w,blocked((t,)))-vdot(w,orig((t,)))
        assert change==clock*deg*delta and change
        print("Blocking only this transmitter changes the unary size",deg+1,"weight by",S.N(change,12),flush=True)
if __name__=="__main__":verify()
