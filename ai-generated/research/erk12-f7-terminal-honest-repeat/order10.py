#!/usr/bin/env python3
"""Exact strict order-ten tableau with a genuinely coupled honest repeat."""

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

def init(a,cl,u_index,x=0,y=0):
    if len(cl)!=8:raise ValueError("exactly eight other honest clocks")
    one=a*0+1;zero=a*0
    b=a+qp(a)/qd(a);T=[a,b]+list(cl);v=T[-1];z=T[-2];u=T[u_index]
    assert 2<=u_index<N-2
    S0=[zero,one]+T[1:]
    weights=[moment(poly(S0[:j]+S0[j+1:]),one=one)/prod(t-q for i,q in enumerate(S0)if i!=j)for j,t in enumerate(S0)]
    lam=[zero]+weights[2:]; head=[weights[1],weights[0]]
    L=[zero]+[one/(kp(t)*prod(t-r for i,r in enumerate(T)if i not in (0,j)))for j,t in enumerate(T)if j]
    tt=2*(u-a)/(2*u-v);omega=-v*tt/2;lp=lam[u_index]/2;lm=lp
    c=(omega+a)/(lp*u)
    beta=-lam[-2]*z*(z-v)/(3*L[-2])
    h=[lam[-2]*(2*z-z*z/v)/L[-2],lam[-1]*v/L[-1]]
    p=lambda t:(h[0]*(v-t)+h[1]*(t-z))/(v-z)+(x+y*t)*(t-z)*(t-v)
    nu=[l*p(t)for l,t in zip(L,T)]
    P=[(t-v)*l for t,l in zip(T,L)]
    H=[[qd(t)for t in T],[t*qd(t)+qp(t)for t in T]]
    for j in range(2,5):H.append([kp(t)*prod(t-s for s in T[:j])for t in T])
    e=[one]+[zero]*(N-1)
    return locals()
def equations(a,cl,u_index,x=0,y=0,nth=True):
    D=init(a,cl,u_index,x,y)
    T,lam,v,nu,L,P,H,beta,e,zero,one=(D[k]for k in ("T","lam","v","nu","L","P","H","beta","e","zero","one"))
    M=[];rhs=[];tags=[]
    def row(f,y,tag):
        M.append([f(i,j)for i,j in PAT]);rhs.append(y);tags.append(tag)
    for k in range(N-1):
        for j in range(3 if k<N-2 else 1):
            b=lam[k]*T[k]**(j+1)/(j+1)-v**j*nu[k]/(j+1)
            if j==2:b+=beta*P[k]
            row(lambda i,u:T[i]**j if u==k else zero,b,("pure",k,j))
    for i in range(1,N-2):
        for j in range(1 if i==1 else 2):
            row(lambda u,v:H[j][v]if u==i else zero,-lam[i]*qp(T[i])*T[i]**j,("H5",i,j))
    for j,h in enumerate([e]+H[2:4]):
        if nth:row(lambda i,k:nu[i]*h[k]/lam[i],zero,("nuB",j))
        row(lambda i,k:P[i]*h[k]/lam[i],zero,("PB",j))
        row(lambda i,k:T[i]**3*h[k],sum(w*t**4*x/4 for w,t,x in zip(lam,T,h)),("D3",j))
    return M,rhs,tags,D

def linear_family(a,cl,iu,pb=False,d3=False):
 M,y,t,d=equations(a,cl,iu,nth=False)
 _,u,_,_=equations(a,cl,iu,x=F(1),nth=False)
 _,w,_,_=equations(a,cl,iu,y=F(1),nth=False)
 ret=[j for j,tt in enumerate(t)if tt[0] not in ("PB","D3")or (pb and tt[0]=="PB")or(d3 and tt[0]=="D3")]
 A=[M[j]+[y[j]-u[j],y[j]-w[j]]for j in ret]
 rhs=[y[j]for j in ret]
 return A,rhs,[t[j]for j in ret],d

def exact_res(a,cl,iu=6):
    A,b,t,d=linear_family(a,cl,iu,True,True)
    U,res,R,C=exact_linear(A,b)
    F0=[j for j in range(len(A[0]))if j not in C]
    assert F0[-1]==len(A[0])-1
    basis=[U]
    for i in range(len(F0)):
        w=[F(0)]*len(F0);w[i]=F(1)
        base=exact_linear(A,b,w)[0]
        basis.append([z-y for z,y in zip(base,U)])
    B=S.Matrix(basis).T;Y=S.symbols('y')
    x0=B[-2,0]+Y*B[-2,-1]
    m,r,t,d=equations(a,cl,iu,x0,Y,nth=True)
    Wrows=[m[i]for i,k in enumerate(t)if k[0]=="nuB"]
    G=(S.Matrix(Wrows)*B[:-2,:]).applyfunc(S.expand)
    E=G[:,1:-1]
    v=(-G[:,0]-Y*G[:,-1]).applyfunc(S.expand)
    R,C=modpiv(E.subs(Y,F(1,76543)).tolist())
    assert len(R)==2
    k=next(i for i in range(3) if i not in R)
    piv=E[R,C].det(method="domain-ge")
    rt=S.cancel(E[R+[k],C].row_join(v[R+[k],:]).det(method="domain-ge")/piv)
    roots=S.Poly(S.fraction(rt)[0],Y).intervals(eps=F(1,10**12))
    return roots,rt,E,v,B,Y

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


def get_packet():
    a=F(9,50);cl=list(map(F,["7/100","21/100","8/25","12/25","29/50","3/4","83/100","19/20"]))
    roots,gate,E,v,B,Y=exact_res(a,cl)
    Y0=F(-18067649402247094994725651881997508233417,16540424028292158282456250575124502640000000)
    assert S.cancel(gate.subs(Y,Y0))==0
    x0=B[-2,0]+Y0*B[-2,-1]
    M,rhs,tags,dat=equations(a,cl,6,x0,Y0)
    W,res,R,C=exact_linear(M,rhs)
    assert len(R)==43 and not any(res)
    dat.update(uw=dat["u_index"],y=Y0,x=x0)
    return dense(W),dat
def W_row(B,y):return [vdot(row,y)for row in B]
def plus_row(B,w):return [sum(w[i]*B[i][j]for i in range(N))for j in range(N)]
def tableau(W,d):
    T,la,old,ix,A0ratio,ccc,om,lp,nu0=(d[k]for k in ("T","lam","head","uw","tt","c","omega","lp","nu"))
    nu=[w/A0ratio for w in nu0]
    B=[W[0]]+[[q/la[i]for q in W[i]]for i in range(1,N)]
    full=[row+[F(0)]for row in B]+[[a-ccc*b for a,b in zip(B[ix],nu)]+[F(0)]]
    Tf=T+[d["u"]]
    Dval=[[sum(D0[k,j]*(1-t)**k for k in range(4))for j in range(7)]for t in Tf]
    Ival=[[sum(D0[k,j]*(1-t)**(k+1)/(k+1)for k in range(4))for j in range(7)]for t in Tf]
    A=[[F(0)]*19 for _ in range(19)]
    for i in range(7):
        for j in range(i):A[i][j]=A0[i,j]
    ids=list(range(7,17))+[18]
    for i in range(N+1):
        row=A[ids[i]]
        for j in range(7):row[j]=Ival[i][j]-sum(full[i][k]*Dval[k][j]for k in range(i))
        for j in range(i):row[ids[j]]=full[i][j]
    for j in range(7):A[17][j]=Ival[0][j]+sum(nu[k]*Dval[k][j]for k in range(N))
    for j in range(N):A[17][ids[j]]=-nu[j]
    s=om/lp
    A[18][17]=s;A[18][7]-=s
    weights=[old[0]]+[F(0)]*5+[old[1]]+[F(1)]+la[1:]+[-F(1),lp]
    weights[ids[ix]]-=lp
    return A,weights,B,full,ids,nu
def verify():
    W,d=get_packet()
    A,score,B,full,ids,nu=tableau(W,d)
    a,T,lam,H,e,nu0,P,ix,c,om=(d[k]for k in ("a","T","lam","H","e","nu","P","uw","c","omega"))
    assert all(score[i]for i in (0,6,*range(7,19)))
    assert c and om and B[1][0]
    assert all(A[i][j]==0 for i in range(19)for j in range(i,19))
    c0=list(map(sum,A))
    assert c0==list(map(sum,raw_rows))+[1-t for t in T]+[1-a,1-T[ix]]
    assert all(vdot(score,[z**j for z in c0])==F(1,j+1)for j in range(11))
    assert list(map(lambda z:z[0],B))[1]==-qp(T[1])/qd(a)
    assert all(vdot(B[i],h)==-qp(T[i])*T[i]**j for i in range(1,N)for j,h in enumerate(H[:2]))
    assert all(vdot(nu,h)==0 for h in [e]+H)
    assert all(vdot(q,h)==0 for q in [plus_row(B,nu),plus_row(B,P)] for h in [e]+H[:4])
    assert all(full[-1][i]-full[ix][i]==-c*nu[i]for i in range(N))
    assert any(nu)
    @lru_cache(None)
    def actual(t):
        v=[F(1)]*19
        for child in t:
            y=actual(child);k=n(child)
            v=[v[i]*k*sum(A[i][j]*y[j]for j in range(i))for i in range(19)]
        return v
    f=next(t for t in trees(5) if h(t).subs(X,1-a)!=0)
    r=actual((f,));assert r[7]==r[17] and r[7]!=(1-a)**5
    assert actual(((f,),))[8]!=(1-T[1])**6
    actual9=None
    ct=0
    for n0 in range(1,11):
        for t in trees(n0):
            z=actual(t);d0=z[17]-z[7];d1=z[18]-z[ids[ix]]
            assert vdot(score,z)==F(1,n0),(n0,t)
            if n0<=8:assert d0==0 and d1==0
            if n0==9:
                assert d1==c*d0
                if d0 and actual9 is None:actual9=t,d0,d1
            ct+=1
    assert actual9 and ct==1205
    _,m,hval=actual9
    assert om*m and hval
    t=()
    for j in range(10):t=(t,)
    err=vdot(score,actual(t))-F(1,11)
    assert err
    print("All",ct,"original conditions through ordinary order ten.",flush=True)
    print("Genuine first coupled difference at grade nine:",S.N(m,14),S.N(hval,14),flush=True)
    print("Blocked direct terminal tap changes order-ten unary condition by",S.N(9*om*m,14),flush=True)
    print("An order-eleven chain fails with residual",S.N(err,15),flush=True)
if __name__=="__main__":verify()
