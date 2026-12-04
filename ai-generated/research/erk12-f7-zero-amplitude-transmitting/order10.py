
import sympy as S
from functools import lru_cache
from math import prod
F=S.Rational
N=11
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
def setup(a,cl,beta=0,frac=None):
    one=a*0+1;zero=a*0
    if frac is None:frac=one/8
    b=a+qp(a)/qd(a)
    T=[a,b]+list(cl)+[zero]
    assert len(T)==N
    nod=[T[-1],one]+T[1:-1]
    weights=[moment(poly(nod[:k]+nod[k+1:]),one=one)/prod(t-u for j,u in enumerate(nod)if j!=k)for k,t in enumerate(nod)]
    mass=[zero]+weights[2:]+[frac]
    head=[weights[1],weights[0]-frac]
    c=T[-2]
    beta0=2*a*c/3
    alpha=-a*c*c/2-beta*c
    L=[mass[i]*T[i]for i in range(N)]
    H=[[qd(t)for t in T],[t*qd(t)+qp(t)for t in T]]
    for d in range(2,6):H.append([kp(t)*prod(t-u for u in T[:d]) for t in T])
    E=[one]+[zero]*(N-1)
    return locals()
def linear(a,cl,beta=0,frac=None,shape3=False,xi=None,prepaid=0):
    dat=setup(a,cl,beta,frac)
    T,mass,H,E,L,alpha,beta0,zero,one=(dat[k]for k in ["T","mass","H","E","L","alpha","beta0","zero","one"])
    M=[];rhs=[];tags=[]
    def row(p,y,tag):
        M.append([p(i,j)for i,j in PAT]);rhs.append(y);tags.append(tag)
    for k in range(N-1):
        row(lambda i,j:(T[i]-a)if j==k else zero,
            mass[k]*(T[k]**2/2-a*T[k]),("M1",k))
        if k!=N-2:
            row(lambda i,j:(T[i]**2-beta0)if j==k else zero,
                mass[k]*(T[k]**3/3-beta0*T[k]),("Q2",k))
    for k in range(1,N-2):
        for d in range(1 if k==1 else 2):
            row(lambda i,j:H[d][j]if i==k else zero,
                -mass[k]*qp(T[k])*T[k]**d,("H5",k,d))
    for d,e in enumerate([E]+H[2:]):
        row(lambda i,j:e[j],vdot(L,e),("nu",d))
    if shape3:
        for k in range(N-2):
            row(lambda i,j:(T[i]**3+alpha+beta*T[j])if j==k else zero,
                mass[k]*T[k]**4/4+(alpha+beta*T[k])*L[k],("Q3",k))
    for d,e in enumerate([E]+H[2:4]):
        row(lambda i,j:T[i]**4*e[j],sum(x*t**5*h/5 for x,t,h in zip(mass,T,e)),("Q4",d))
    for d,e in enumerate([E]+H[2:5]):
        row(lambda i,j:T[i]**3*e[j],sum(x*t**4*h/4 for x,t,h in zip(mass,T,e)),("D3",d))
    if xi is not None:
        nu=charted_nu(dat,xi);dat["nu"]=nu
        row(lambda i,j:one if j==1 else zero,L[1]-nu[1],("nu_pivot",1))
        if prepaid:
            for d,e in enumerate([E]+H[2:5]):
                if prepaid==1 and d==3:continue
                row(lambda i,j:nu[i]/mass[i]*e[j],zero,("N",d))
            if prepaid>1:
                for d,e in enumerate([E]+H[2:4]):
                    row(lambda i,j:nu[i]*T[i]/mass[i]*e[j],zero,("nuTB",d))
    return M,rhs,tags,dat
def dense(w,zero=0):
    B=[[zero]*N for _ in range(N)]
    for (i,j),x in zip(PAT,w):B[i][j]=x
    return B

def next_column(dat,j):
    T,mass,a,v,bb=(dat[k]for k in ("T","mass","a","c","beta0"))
    r=mass[j]*(T[j]**2/2-a*T[j])
    s=mass[j]*(T[j]**3/3-bb*T[j])
    vv=3*(s-bb*r/a)/v**2
    ww=((v-a)*vv-r)/a
    return vv,ww
def charted_nu(dat,xi):
    T,mass,a,v,one,zero=(dat[k]for k in ("T","mass","a","c","one","zero"))
    U=T[1:-1];sig=[one/(kp(t)*prod(t-s for s in U if t!=s))for t in U]
    j=N-3
    m1=mass[j]*T[j]-sum(next_column(dat,j))
    m2=mass[j+1]*v*v/(2*a)
    at0=m1/sig[-2];at1=m2/sig[-1]
    x,y=U[-2:]
    P=lambda t:(at0*(y-t)+at1*(t-x))/(y-x)+xi*(t-x)*(t-y)
    return [zero]+[s*P(t)for s,t in zip(sig,U)]+[zero]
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
a=F(1,4);cl=list(map(F,["1/11","2/13","4/13","6/11","7/11","8/11","9/11","10/11"]))
def try_linear():
    for param in ((None,0),(F(1,34743),0),(F(1,34743),1),(F(1,34743),2)):
        xi,pay=param
        M,rhs,tags,dat=linear(a,cl,xi=xi,prepaid=pay)
        R,C=modpiv(M);_,CA=modpiv([row+[y]for row,y in zip(M,rhs)])
        print("xi,pay",param,"shape",len(M),len(PAT),"ranks",len(C),len(CA),[x for i,x in enumerate(tags)if i not in R],flush=True)
        if len(C)==len(CA):
            x,res,_,_=exact_linear(M,rhs)
            assert not any(res)
            print("exact rational zero; max length",max(len(str(t))for t in x),flush=True)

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

def apply_row(B,y):return [vdot(row,y)for row in B]
def left(c,B):return [sum(c[i]*B[i][j]for i in range(N))for j in range(N)]
def raw_tableau(dat,weighted):
    a,T,mass,head,nu=(dat[k]for k in ("a","T","mass","head","nu"))
    B=[weighted[0]]+[[z/mass[i]for z in weighted[i]]for i in range(1,N)]
    D=[[sum(D0[k,j]*(1-t)**k for k in range(4))for j in range(7)]for t in T]
    I=[[sum(D0[k,j]*(1-t)**(k+1)/(k+1)for k in range(4))for j in range(7)]for t in T]
    idx=list(range(7,17))+[18]
    w=-a/mass[-1]
    A=[[F(0)]*19 for _ in range(19)]
    for i in range(7):
        for j in range(i):A[i][j]=A0[i,j]
    for i in range(N):
        row=A[idx[i]]
        for j in range(7):row[j]=I[i][j]-sum(B[i][k]*D[k][j]for k in range(i))
        for j in range(i):row[idx[j]]=B[i][j]
    for j in range(7):A[17][j]=I[0][j]+sum(nu[k]*D[k][j]for k in range(N))
    for j in range(N-1):A[17][idx[j]]=-nu[j]
    A[18][17]=w;A[18][7]-=w
    score=[head[0]]+[F(0)]*5+[head[1]]+[1]+mass[1:-1]+[-1,mass[-1]]
    return A,score,B,idx
def exact_verify(dat,weighted,order=10):
    A,score,B,idx=raw_tableau(dat,weighted)
    a0,T,mass,nu,H,E=(dat[k]for k in ("a","T","mass","nu","H","E"))
    assert qp(T[1])+B[1][0]*qd(T[0])==0 and B[1][0]!=0
    assert T[1]*qp(T[1])+B[1][0]*(T[0]*qd(T[0])+qp(T[0]))==0
    assert all(vdot([T[i]**j*mass[i] for i in range(N)],[B[i][0]for i in range(N)])==0 for j in range(5))
    assert all(A[i][j]==0 for i in range(19)for j in range(i,19))
    assert list(map(sum,A))==[sum(raw_rows[i])for i in range(7)]+[1-t for t in T[:-1]]+[1-a0,1]
    assert all(sum(score[k]*sum(A[k])**j for k in range(19))==F(1,j+1) for j in range(11))
    for i in range(1,N):
        for j in range(2):assert vdot(B[i],H[j])==-qp(T[i])*T[i]**j
    symbolic_nu=[mass[i]*T[i]-sum(weighted[j][i]for j in range(N))for i in range(N)]
    assert symbolic_nu==nu
    assert all(vdot(nu,h)==0 for h in [E]+H)
    Nv=left(nu,B)
    assert all(vdot(Nv,h)==0 for h in [E]+H[:4])
    # The two scored earlier/later rough primitive amplitudes are genuine, but
    # the second raw clock is honest and detects their first true extension.
    @lru_cache(None)
    def exact(tree):
        v=[F(1)]*19
        for child in tree:
            y=exact(child);k=n(child)
            v=[v[i]*k*sum(A[i][j]*y[j]for j in range(i))for i in range(19)]
        return v
    ext=next(t for t in trees(5) if h(t).subs(X,1-a0)!=0)
    d0=exact((ext,));assert d0[7]!= (1-a0)**5 and d0[7]==d0[17]
    dd=exact(((ext,),));assert dd[8]!=(1-T[1])**6
    for k in range(1,order+1):
        for t in trees(k):
            z=exact(t)
            assert vdot(score,z)==F(1,k),(k,t)
    t=()
    for j in range(order):t=(t,)
    r=vdot(score,exact(t))-F(1,order+1)
    assert r
    print("All",sum(len(trees(i))for i in range(1,order+1)),"original weights through",order,"; first failed chain residual (approx.)",S.N(r,15),flush=True)
    return r
if __name__=="__main__":
    M,rhs,tags,dat=linear(a,cl,xi=F(1,34743),prepaid=1)
    x,res,R,C=exact_linear(M,rhs)
    assert not any(res) and len(R)==50
    W=dense(x)
    exact_verify(dat,W)
