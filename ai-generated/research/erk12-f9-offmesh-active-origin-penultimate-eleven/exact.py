"""Literal linear cardinal mesh and true original lower/fifth readouts."""
from fractions import Fraction as F
from itertools import permutations,product
from model import dot,nd,ev,I,cardinal,solve

def evs(xs,ys,y):
    from math import prod
    return sum(z*prod((y-v)/(x-v)for j,v in enumerate(xs)if i!=j)
               for i,(x,z)in enumerate(zip(xs,ys,strict=True)))

def det(M):
    from math import prod
    n=len(M)
    return sum((-1)**sum(q[i]>q[j]for i in range(n)for j in range(i+1,n))*prod(M[i][q[i]]for i in range(n))
               for q in permutations(range(n)))

def parameters(C,d_r):
    return tuple(C(x)for x in (F(2,5),F(31,50),F(17,100),F(53,100),F(1,2),F(3,4),d_r))

def cubic(w,C,d_r):
    tau,rho0,u,b,a,k,d_r=parameters(C,d_r)
    O,Z=C(1),C(0)
    t,r,v=tau/b,rho0/b,u/b
    S=[Z,tau,rho0,u,b,k,O,w]
    d_t=t*(t-C(F(3,2)))
    p=(r**3/3+(1-r/3)*d_r-r*r/2-d_r)/(t*(t-1))
    old=r*r/2+d_r-t*p
    oldt=t*t/2+d_t
    Y=[O,Z,t,r]
    A,B,E=solve([[x,x*x,x**3]for x in (O,t,r)],[-O/2,t*d_t,r*d_r])
    G=[nd(S[:i]+S[i+1:])for i in range(8)]
    p0=nd(S)
    def intpow(q,j):return sum(C(z)/(i+j+1)for i,z in enumerate(q))
    def col(j):
        g0,gt,gr,gv,gb,*_=[(x-a)*intpow(q,j)for x,q in zip(S,G,strict=True)]
        D=lambda x:(x-t)*gb/(2*(t-1))+(x-1)*gt*d_t/(t-1)
        Gv=evs(Y,[-gb/4,D(Z),gt*(oldt-t**4/4),gr*(old+p*t**3-r**4/4)],v)
        Hv=evs(Y,[Z,-D(Z)/2,-gt*oldt/2,gr*(-old/2+t*d_t*p)],v)
        quart=gv*(A*v*v/2+B*v**3/3+E*v**4/4)+D(v)*(A+B*(1-v/3))+E*Gv-Hv
        return [intpow(p0,j),D(r)-gr*d_r,quart]
    cols=[col(i)for i in range(4)]
    return solve(list(map(list,zip(*cols[:3]))),[-x for x in cols[3]])+[O]

def low(w,z,C,check=False,d_r=None):
    tau,rr,u,b,a,k,d_r=parameters(C,d_r)
    O,Z=C(1),C(0)
    T=[Z,tau,rr,u,*z,w,b,k,O]
    g,lam=cardinal(T)
    gg=[g0*(t-a)for t,g0 in zip(T,g,strict=True)]
    gg=[value/gg[8]for value in gg]
    Y=[O]+[t/b for t in T[:9]]
    q=[O]+gg[:9]
    t=Y[2];d_t=t*(t-C(F(3,2)))
    slope=(q[2]*d_t+O/2)/(t-O)
    d=[(-O/2+slope*(y-O))/v for y,v in zip(Y,q,strict=True)]
    if check:assert d[3]==d_r and d[1]!=0
    tar=lambda j:[Y[j]**2/2+d[j],Y[j]**3/3+(1-Y[j]/3)*d[j],(Y[j]-1)*d[j]/2]
    v=tar(2)
    taps=[[d[1]],[v[0],(v[2]+v[0]/2)/d[1]]]
    M=[Y,[x*x for x in Y],d,[x**3 for x in Y],[x*y for x,y in zip(Y,d,strict=True)],
       [x**4 for x in Y],[x*x*y for x,y in zip(Y,d,strict=True)],[(x-1)**3/g for x,g in zip(Y,q,strict=True)]]
    pol=[[-O/4,Z]]
    for i in range(2):
        y=Y[i+1]
        pol.append([q[i+1]*(dot(M[3],taps[i])-y**4/4),q[i+1]*dot(M[4],taps[i])])
    def fit(y,j):return evs(Y[:4],[x[j]for x in pol],y)
    for i in range(2,8):
        j=i+1
        y=Y[j]
        target=tar(j)
        if i>=3:target +=[y**4/4+fit(y,0)/q[j],fit(y,1)/q[j]]
        m=min(j,5)
        taps.append(solve([r[:m]for r in M[:m]],target[:m])+[Z]*(j-m))
        if i==2:pol.append([q[j]*(dot(M[3],taps[i])-y**4/4),q[j]*dot(M[4],taps[i])])
        if check:assert all(dot(r,taps[i])==a for r,a in zip(M,target))
    taps.append([Z]*9)
    LL=[[],[O],[Z,Z],[O,Z,Z]]
    for i,ra in enumerate(taps):
        LL.append([Y[i+1]-sum(ra),ra[0],Z,Z]+ra[1:])
    LL.extend([[t/b]+[Z]*(j+3)for j,t in enumerate(T[9:],9)])
    assert [len(row)for row in LL]==list(range(15))
    return dict(T=T,Y=Y,d=d,g=g,gg=gg,mass=lam,q=b,rho=1-a,R=LL,M=M,taps=taps,quartic=pol)

def gate(d,C):
    O,Z=C(1),C(0)
    T,Y,L,M,taps,rho,m=(d[k]for k in ('T','Y','R','M','taps','rho','mass'))
    K=lambda x:x*(x-rho)*(2*x-rho)
    a=[w*K(1-t)for w,t in zip(m,T,strict=True)]
    c=[(2*(1-t)/rho-1)**2 for t in T]
    V=M[5:]
    R=[[sum(a[i]*c[i]**k*(dot(v,taps[i])-(Y[i+1]**5/5 if j==0 else Z))
            for i in range(9))for j,v in enumerate(V)]for k in (0,1)]
    N=[]
    for i in (5,6,7):
        w=solve([r[:5]for r in M[:5]],[-r[i]for r in M[:5]])
        N.append(dict(list(enumerate(w))+[(i,O)]))
    A=[[sum(v[j]*r for j,r in n.items())for v in V]for n in N]
    D=[r-c[7]*q for r,q in zip(R[1],R[0],strict=True)]
    return dict(eq=det(A[:2]+[D]),A=A,N=N,R=R,a=a,c=c,D=D)

def pay(d,G,C):
    Z=C(0)
    A,N,R,a,c,D=(G[k]for k in ('A','N','R','a','c','D'))
    g=a[6]*(c[6]-c[7])
    assert g and a[7]
    assert det([r[:2]for r in A[:2]])!=0 and det(A)!=0
    U=solve([[g*r[j]for r in A[:2]]for j in range(2)],[-q for q in D[:2]])
    assert D[2]+g*dot(U,[r[2]for r in A[:2]])==0
    P=[-b-a[6]*dot(U,[r[i]for r in A[:2]])for i,b in enumerate(R[0])]
    Q=solve([[a[7]*r[i]for r in A]for i in range(3)],P)
    # Augmented donor feature index 0 is old Euler, then genuine regulars.
    col=lambda j:1 if j==0 else 3+j
    for i,(v,n) in ((6,(U,N[:2])),(7,(Q,N))):
        row=d['R'][i+4]
        for p,h in zip(v,n,strict=True):
            for j,q0 in h.items():row[col(j)]+=p*q0
            row[0]-=p*sum(h.values())
    return d

def words(d,C):
    Z,O=C(0),C(1)
    Y,T,G,R,M,rho,g,m=(d[k]for k in ('Y','T','gg','R','M','rho','g','mass'))
    y=[Z,O,Z,O]+[t/d['q']for t in T]
    a=[w*(1-t)*(1-t-rho)*(2-2*t-rho)for w,t in zip(m,T,strict=True)]
    c=[(2*(1-t)/rho-1)**2 for t in T]
    data={():([O]*15,[O])}
    for n in range(1,6):
        for ww in product('LY',repeat=n):
            x,p=data[ww[1:]]
            U,P=([dot(r,x)for r in R],I(p))if ww[0]=='L'else ([v*a for v,a in zip(y,x,strict=True)],[Z]+p)
            data[ww]=U,P
            assert U[:2]==U[2:4] and U[1]==U[12]
            d0=[v-ev(P,u)for v,u in zip(U[4:],y[4:],strict=True)]
            if n<=4:
                p0=solve([[y[i+4]**j for j in range(n)]for i in range(n)],[G[i]*d0[i]for i in range(n)])
                assert all(ev(p0,y[i+4])==G[i]*d0[i]for i in range(9))
                assert ev(p0,O)==U[1]-ev(P,O)
            else:
                assert dot(a,d0)==0 and dot([v*x for v,x in zip(a,c,strict=True)],d0)==0
    assert len(data)==63
    return data
