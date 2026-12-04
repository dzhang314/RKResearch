#!/usr/bin/env python3
"""Exact seven-clock mesh existence and F7+12 tableau replay; ordinary order 8 only."""
from functools import lru_cache
from math import prod
import sympy as S
import mpmath as numeric
numeric.mp.dps=155
numeric.iv.dps=150
mp=numeric
interval_mode=False
X,z=S.symbols("X z")
Q=S.Rational
num=lambda r:mp.mpf(int(S.numer(r)))/int(S.denom(r))
def close0(x, tol="1e-55"):
    return (0 in x and x.delta<mp.mpf(tol)) if interval_mode else abs(x)<mp.mpf(tol)
def live(x):return not (0 in x) if interval_mode else x!=0

raw_rows=[[],[Q(1,5)],[Q(3,40),Q(9,40)],[Q(44,45),Q(-56,15),Q(32,9)],
 [Q(19372,6561),Q(-25360,2187),Q(64448,6561),Q(-212,729)],
 [Q(9017,3168),Q(-355,33),Q(46732,5247),Q(49,176),Q(-5103,18656)],
 [Q(35,384),0,Q(500,1113),Q(125,192),Q(-2187,6784),Q(11,84)]]
A0=S.Matrix([r+[S.S(0)]*(7-len(r))for r in raw_rows])
D0=S.Matrix([
 [1,0,0,0,0,0,0],
 [-Q(1337,240),0,Q(8432,1113),-Q(27,8),-Q(2187,4240),Q(66,35),0],
 [Q(1409,160),0,-Q(6432,371),Q(287,16),-Q(19683,8480),-Q(143,35),-3],
 [-Q(2033,480),0,Q(1552,159),-Q(233,16),Q(24057,8480),Q(11,5),4]])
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
qpoly=X**2*(1-X)**2; K=X*(X-1)
qsym=[h(t)for t in trees(5)]
assert all(S.rem(v,S.Poly(K,X).as_expr(),X)==0 and S.integrate(v,(X,0,1))==0 for v in qsym)
assert S.Matrix([[S.Poly(v,X).nth(i)for i in range(5)]for v in qsym]).rank()==2
ls6=[h(t)for t in trees(6)if all(n(u)<=4 for u in t)]
assert all(S.rem(v,K,X)==0 for v in ls6)
assert S.Matrix([[S.Poly(v,X).nth(i)for i in range(6)]for v in qsym+ls6]).rank()==4
# R is an actual grade-six combination with zero old and nominal entries.
Pshort=[list(exact_profile(t))+[int(k+1==n(t))for k in range(6)]for j in range(1,7)for t in trees(j)if all(n(u)<=4 for u in t)]
Pall=[list(exact_profile(t))+[int(k+1==n(t))for k in range(6)]for j in range(1,7)for t in trees(j)]
assert S.Matrix(Pshort).rank()==S.Matrix(Pall).rank()==11


def poly(ns):
    p=[1]
    for x in ns:
        q=[0]*(len(p)+1)
        for i,y in enumerate(p):q[i]=q[i]-x*y;q[i+1]=q[i+1]+y
        p=q
    return p
def val(p,x):return sum(z*x**k for k,z in enumerate(p))
def I(p,x):
    if type(x) is int:x=Dual(mp.mpf(x)) if any(hasattr(q,'g')for q in p) else mp.mpf(x)
    return sum(z*x**(k+1)/(k+1)for k,z in enumerate(p))

def dd(x):
    y=x.v if hasattr(x,'g') else x
    if interval_mode:assert not (0 in y)
    else:assert y!=0
    return x
def interpvals(ts,vs):
    ans=[0]*len(ts)
    for j,t in enumerate(ts):
        u=ts[:j]+ts[j+1:]
        p=poly(u);z=vs[j]/dd(prod(t-i for i in u))
        for k,e in enumerate(p):ans[k]+=z*e
    return ans
def solve_v(ts,h):
    o=[]
    for j,t in enumerate(ts):
        u=ts[:j]+ts[j+1:]
        o.append(sum(z*w for z,w in zip(poly(u),h))/dd(prod(t-i for i in u)))
    return o

# (a,u,v,w,d,e,f); only a and f are chosen; u is the forward contact,
# and v pays the latest singleton's third pure moment with receivers a and v.
jp=[S.Poly(S.jacobi(k,1,1,2*X-1),X).monic().as_expr()for k in range(3,8)]
def pencil(a0,f0):
    a,f=Q(a0),Q(f0)
    u=a*(3-5*a)/(2-4*a)
    v=f*(3*a-2*f)/(6*a-3*f)
    known=[a,u,v,f]
    assert all(0<k<1 for k in known)and len(set(known))==4
    coef=S.Matrix([[h.subs(X,k)for h in jp[:4]]for k in known]).inv()*S.Matrix([-jp[4].subs(X,k)for k in known])
    R=S.Poly(jp[4]+sum(z*p for z,p in zip(coef,jp[:4])),X)
    base=S.Poly(S.prod(X-k for k in known),X)
    cub=R.exquo(base)
    return known,R,cub
def exact_mesh(a0,f0,perm=(0,1,2),cert=False):
    known,R,cub=pencil(a0,f0); a,u,v,f=known
    ivals=cub.intervals(eps=Q(1,10**112))
    assert len(ivals)==3 and all(m==1 and 0<lo and hi<1 for (lo,hi),m in ivals)
    zs=[]
    for (lo,hi),m in ivals:
        zs.append(mp.mpf([num(lo).a,num(hi).b]) if cert else (num(lo)+num(hi))/2)
    for i,t in enumerate(zs):
        assert all(live(t-num(x))for x in known)
        assert all(live(t-y)for y in zs[:i])
    w,d,e=[zs[j]for j in perm]
    return [num(a),num(u),num(v),w,d,e,num(f)]

def core(T,theta,qa=0):
    a,u,v,w,d,e,f=T
    nu=[1/dd(prod(t-s for j,s in enumerate(T)if i!=j))for i,t in enumerate(T)]
    K=[t*(t-1)for t in T]
    L=[I(poly([0,1]+T[:i]+T[i+1:]),1)*nu[i]/dd(K[i])for i in range(7)]
    pure=lambda j,i:L[i]*T[i]**(j+1)/(j+1)
    P=[[0]*7 for _ in range(7)]
    def put(k,rows,rhs):
        for i,z in zip(rows,solve_v([T[j]for j in rows],rhs)):P[i][k]=z
    def co(k,j):
        return (sum(T[i]**j*P[i][k]for i in range(7))-pure(j,k))*K[k]/nu[k]
    put(6,[0,2],[pure(0,6),pure(1,6)])
    k3=co(6,3)
    z=theta*L[5]
    P[0][5]=z
    put(5,[1,2,3,6],[pure(j,5)+(k3*nu[5]/K[5] if j==3 else 0)-z*a**j for j in range(4)])
    k4=interpvals([e,f],[co(5,4),co(6,4)])
    k5=interpvals([e,f],[co(5,5),co(6,5)])
    def rhs(k,mu):
        t=T[k]
        return [pure(j,k)+[0,0,0,k3,val(k4,t),val(k5,t)+mu*(t-e)*(t-f)][j]*nu[k]/K[k]for j in range(6)]
    put(0,list(range(6)),rhs(0,0))
    delta=P[4][0]-nu[4]*(P[0][0]-qa)/nu[0]
    mu=-delta/dd((d-a)*nu[4]*(a-e)*(a-f)*nu[0]/K[0])
    for k in range(5):
        rows=list(range(6))if k<4 else [0,1,2,3,5,6]
        put(k,rows,rhs(k,mu))
    def lift(j,k):
        t=T[k]
        return K[j]/K[k]*prod((T[j]-T[l])/(t-T[l])for l in range(4)if k!=l)
    D=[sum(P[i][j]*lift(j,0)for j in range(7))-nu[i]*(P[0][0]-qa)/nu[0] for i in range(7)]
    return dict(P=P,nu=nu,K=K,L=L,lift=lift,D=D,k3=k3,k4=k4,k5=k5,mu=mu)
PH=[0,1,2,3,4,0,5,3,1,6,0,2]
def dot(A,B):return sum(x*y for x,y in zip(A,B))
def det3(x,y,z):return sum(x[i]*(y[(i+1)%3]*z[(i+2)%3]-y[(i+2)%3]*z[(i+1)%3])for i in range(3))
def construct(T,buildA=True):
    a,u,v,w,d,e,f=T
    th=mp.mpf(1)/7;qa=mp.mpf(0)
    p=core(T,th,qa)
    P0,K,nu,L,lift=[p[k]for k in ('P','K','nu','L','lift')]
    assert close0(p['D'][2])
    h0=K;h3=[K[i]*t**3 for i,t in enumerate(T)]
    Qf=lambda t:t*t*(1-t)**2
    Hp=[[2*t*(1-t)*(1-2*t),2*t*t*(1-t)*(1-2*t)+Qf(t)]for t in T]
    Ud=dd(Hp[0][0]*Hp[1][1]-Hp[0][1]*Hp[1][0])
    ys=lambda t,s:((t*Hp[1][1]-s*Hp[1][0])/Ud,(Hp[0][0]*s-Hp[0][1]*t)/Ud)
    U=[[0]*7 for i in range(7)]
    U[1][0]=-Qf(u)/dd(Hp[0][0])
    for i in (2,3):U[i][:2]=ys(-Qf(T[i]),-T[i]*Qf(T[i]))
    corr=[sum((L[2]*U[2][j]-P0[2][j])*lift(j,k)for j in range(7))/nu[2]for k in range(4)]
    P=[r[:]for r in P0]
    for i in range(7):
        for j in range(4):P[i][j]+=nu[i]*corr[j]
    Y=[nu[i]*(P[0][0]-qa)/nu[0]for i in range(7)]
    assert close0(Y[4]-P[4][0])
    assert close0(Y[2]-L[2]*U[2][0])
    Qr=[0]*7
    Qr[0]=qa
    Qr[5],Qr[6]=P[0][5],P[0][6]
    assert live(Qr[6])
    for ix,z in zip(range(1,5),solve_v([T[i]for i in range(1,5)],
                             [-sum(Qr[i]*K[i]*T[i]**j for i in (0,5,6))for j in range(4)])):
        Qr[ix]=z/K[ix]
    h7=[K[i]*prod(T[i]-s for s in T[:4])for i in range(7)]
    Dv=[P[2][j]-L[2]*U[2][j]for j in range(7)]
    t=v*dot(Dv,h7)/dd(dot(Qr,h7))
    sg=[-v*z+t*y for z,y in zip(Dv,Qr)]
    V=[[dot(P[i],h0)/L[i],dot(P[i],h3)/L[i],Y[i]/L[i]]for i in range(7)]
    Sg=[sum(sg[i]*V[i][k]for i in range(7))for k in range(3)]
    cr=ys(-Hp[2][0],-Hp[2][1]);qr=[cr[0],cr[1],1,0,0,0,0]
    Z=lambda i:[dot(P[i],h0)-L[i]*dot(U[i],h0),
                dot(P[i],h3)-L[i]*dot(U[i],h3),Y[i]-L[i]*U[i][0]]
    Zu,Zw=Z(1),Z(3)
    Zdir=[-L[3]*dot(qr,h0),-L[3]*dot(qr,h3),-L[3]*qr[0]]
    starter=-det3(Sg,Zu,Zw)/dd(det3(Sg,Zu,Zdir))
    U[3]=[x+starter*y for x,y in zip(U[3],qr)]
    Zw=Z(3)
    ind=i,j=(0,2)
    dt=dd(Zu[i]*Zw[j]-Zu[j]*Zw[i])
    eta_u=(-Sg[i]*Zw[j]+Sg[j]*Zw[i])/dt
    eta_w=(-Zu[i]*Sg[j]+Zu[j]*Sg[i])/dt
    for k in range(3):assert close0(Sg[k]+eta_u*Zu[k]+eta_w*Zw[k])
    beta_u=sg[1]/L[1]+eta_u;beta_w=sg[3]/L[3]+eta_w
    Rm=[[1,1,1],[f,a,v],[0,t,-v]]
    tr=mp.matrix(Rm)
    dd(tr.det() if hasattr(tr,'det') else mp.det(tr))
    if not buildA:return dict(T=T,theta=th,qa=qa,p=p,t=t,starter=starter,eta=(eta_u,eta_w),
                               Q=Qr,Y=Y,Z=(Zu,Zw),Sg=Sg,sg=sg,ind=ind,dt=dt)
    rho=mp.mpf(1)/32
    b=[rho,L[1]/2,L[2]/2,L[3]/2,L[4],L[0],L[5],L[3]/2,L[1]/2,L[6],-rho,L[2]/2]
    W=mp.zeros(12,7)
    for i in (1,2,3):
        for j in range(7):W[i,j]=b[i]*U[i][j]
    for i in (4,5,6,7,8,9,11):
        l=PH[i]
        for j in range(7):W[i,j]=P[l][j]-sum(W[ii,j]for ii in range(i)if PH[ii]==l)-(Qr[j]if i==5 else 0)
    for j in range(7):W[10,j]=Qr[j]
    F=mp.zeros(12,12)
    for i in (1,2,3,4,5,6,7,8,9,10,11):
        l=PH[i]
        if i in (6,7,8,9,11):
            F[i,0]=Y[l]-(W[l,0] if l in (1,2,3)else 0)
            F[i,5]=W[i,0]-F[i,0]
        elif i==10:F[i,5]=W[i,0]
        else:F[i,0]=W[i,0]
        for l,j in [(1,1),(2,2),(3,3),(4,4),(5,6),(6,9)]:
            if j<i:F[i,j]=W[i,l]
            else:assert close0(W[i,l])
    tap=b[10]*(a+t)
    F[11,10]=tap;F[11,0]-=tap
    for donor,earlier,l,bet in ((7,3,3,beta_w),(8,1,1,beta_u)):
        vals=mp.lu_solve(tr,mp.matrix([b[donor]*x for x in (T[l],T[l]**2/2,bet)]))
        for i,z in zip((9,10,11),vals):F[i,donor]=z;F[i,earlier]-=z
    B=mp.matrix([[F[i,j]/dd(b[i])for j in range(12)]for i in range(12)])
    c=[1-T[i]for i in PH]
    dec=mp.matrix([[num(z)for z in row]for row in D0.tolist()])
    Dval=mp.matrix([[sum(dec[k,j]*x**k for k in range(4))for j in range(7)]for x in c])
    Dint=mp.matrix([[sum(dec[k,j]*x**(k+1)/(k+1)for k in range(4))for j in range(7)]for x in c])
    A=mp.zeros(19,19)
    for i in range(7):
        for j in range(i):A[i,j]=num(A0[i,j])
    AR=Dint-B*Dval
    for i in range(12):
        for j in range(7):A[i+7,j]=AR[i,j]
        for j in range(i):A[i+7,j+7]=B[i,j]
    old=[I(poly([1]+T),1)/prod(-x for x in [1]+T),I(poly([0]+T),1)/prod(1-x for x in [0]+T)]
    fullb=[old[1]]+[mp.mpf(0)]*5+[old[0]]+b
    tt=[T[i]for i in PH]
    de=[mp.matrix([[b[i]*tt[i]**j for i in range(12)]])*B-mp.matrix([[b[i]*tt[i]**(j+1)/(j+1)for i in range(12)]])for j in range(6)]
    s=de[0]*B
    R=mp.matrix([int(i in (0,10))for i in range(12)])
    ret=dict(T=T,theta=th,qa=qa,p=p,t=t,starter=starter,eta=(eta_u,eta_w),Q=Qr,Y=Y,Z=(Zu,Zw),
             Sg=Sg,sg=sg,ind=ind,dt=dt,P=P,U=U,F=F,B=B,ds=de,s=s,R=R)
    return A,fullb,ret
def audit(A,b,max_k=9):
    @lru_cache(None)
    def eval_(t):
        v=[1]*19
        for q in t:
            p=eval_(q);s=n(q)
            v=[v[i]*s*sum(A[i,j]*p[j]for j in range(i))for i in range(19)]
        return v
    err=lambda t:sum(u*v for u,v in zip(b,eval_(t)))-mp.mpf(1)/n(t)
    return [(len(trees(k)),[(t,err(t))for t in trees(k)if not close0(err(t))])for k in range(1,max_k+1)]


seeds=[('67/100',('.81371798','.93614653','.06793975','.5025691362935883')),
       ('23/100',('.07570125','.80158045','.68348493','.5306953208789872')),
       ('1/5',('.92530387','.59917799','.06900367','.46783500992995053')),
       ('23/100',('.07598866','.92904714','.54610446','.822973760263698')),
       ('77/100',('.0767802','.45658923','.34569728','.9238925731465162')),
       ('77/100',('.04393103','.46856164','.92455903','.286050899288961')),
       ('1/4',('.61328594','.92806066','.78244468','.10718248885896134'))]
def Tcoords(a,zs):
    w,d,e,f=zs
    if hasattr(f,'g'):a=f*0+a
    u=a*(3-5*a)/(2-4*a)
    v=f*(3*a-2*f)/(6*a-3*f)
    return [a,u,v,w,d,e,f]
def gates(a,zs):
    T=Tcoords(a,zs);R=poly([0,1]+T);th=(T[0]*0+1)/7
    return [I([0]*j+R,1)for j in range(3)]+[core(T,th)['D'][2]]
def num_mesh(i):
    a,guess=seeds[i];a=num(Q(a))
    zs=list(mp.findroot(lambda *zz:gates(a,list(zz)),[mp.mpf(z)for z in guess],tol=mp.mpf('1e-141'),maxsteps=70))
    return a,zs,Tcoords(a,zs)
class Dual:
    def __init__(self,v,g=(0,)*4):self.v,self.g=v,g
    @staticmethod
    def wrap(o):return o if isinstance(o,Dual) else Dual(o)
    def __add__(self,o):
        o=self.wrap(o);return Dual(self.v+o.v,tuple(a+b for a,b in zip(self.g,o.g)))
    __radd__=__add__
    def __neg__(self):return Dual(-self.v,tuple(-a for a in self.g))
    def __sub__(self,o):return self+-self.wrap(o)
    def __rsub__(self,o):return self.wrap(o)+-self
    def __mul__(self,o):
        o=self.wrap(o);return Dual(self.v*o.v,tuple(a*o.v+self.v*b for a,b in zip(self.g,o.g)))
    __rmul__=__mul__
    def __truediv__(self,o):
        o=self.wrap(o)
        return Dual(self.v/o.v,tuple((a*o.v-self.v*b)/o.v**2 for a,b in zip(self.g,o.g)))
    def __rtruediv__(self,o):return self.wrap(o)/self
    def __pow__(self,k):return Dual(self.v**k,tuple(k*self.v**(k-1)*a for a in self.g)) if k else Dual(1)

def jac(a,T):
    D=[Dual(t,tuple(int(i==j)for j in range(4)))for i,t in enumerate(T)]
    y=gates(a,D)
    return mp.matrix([z.v for z in y]),mp.matrix([z.g for z in y])
def certified_mesh():
    global mp,interval_mode
    ap,center,full=num_mesh(1)
    _,J=jac(ap,center)
    Y=((J)**-1).tolist()
    mid=[Q(numeric.nstr(t,125))for t in center]
    Y=[[Q(numeric.nstr(z,115))for z in row]for row in Y]
    rho=Q(1,10**78)
    mp=numeric.iv;interval_mode=True
    box=lambda lo,hi:mp.mpf([num(lo).a,num(hi).b])
    T=[box(x-rho,x+rho)for x in mid]
    a=num(Q(seeds[1][0]))
    F0,_=jac(a,[num(x)for x in mid]);_,Jbox=jac(a,T)
    W=mp.matrix([[num(z)for z in row]for row in Y])
    U=mp.eye(4)-W*Jbox
    assert all(sum(abs(U[i,j])for j in range(4))<mp.mpf("0.01")for i in range(4))
    assert max(abs(z)for z in W*F0)<num(rho)/100
    W=Tcoords(a,T)
    assert all(0<t and t<1 for t in W)
    assert all(live(x-y)for i,x in enumerate(W)for y in W[:i])
    print("A unique local rank-two mesh. Reflected clocks:",*[numeric.nstr(t,15)for t in full])
    return W



if __name__=="__main__":
    T=certified_mesh()
    A,b,p=construct(T)
    ds,B,rr,s=p['ds'],p['B'],p['R'],p['s']
    TT=[1-num(x)for x in A0*S.ones(7,1)]+[T[i]for i in PH]
    assert all(close0(sum(A[i,j]for j in range(i))-(1-TT[i]))for i in range(19))
    assert all(A[i,j]==0 for i in range(19)for j in range(i,19))
    assert all(live(x)for x in b[7:]+[b[0],b[6]])
    for j in range(12):
        assert close0(sum(b[i]*TT[i]**j for i in range(19))-mp.mpf(1)/(j+1))
    D=mp.matrix([[num(x)for x in row]for row in D0.tolist()])
    ED=mp.matrix([[sum(D[k,j]*(1-T[i])**k for k in range(4))for j in range(7)]for i in PH])
    for j in range(6):
        f=mp.matrix([[b[i]*TT[i]**j for i in range(19)]])*A-mp.matrix([[b[i]*TT[i]**(j+1)/(j+1)for i in range(19)]])
        assert all(close0(x)for x in f[:,:7]+ds[j]*ED)
        assert all(close0(x)for x in f[:,7:]-ds[j])
        assert close0((ds[j]*rr)[0])
        for k in range(7 if j<=2 else 9-j):
            h=mp.matrix([T[i]*(T[i]-1)*T[i]**k for i in PH]);assert close0((ds[j]*h)[0])
    assert live(sum(ds[3][i]for i,x in enumerate(PH)if x==6))
    for row in range(12):
        for k in (0,1):
            Qp=lambda t:t*t*(1-t)**2
            h=[2*T[i]**(k+1)*(1-T[i])*(1-2*T[i])+(k*Qp(T[i]) if k else 0)for i in PH]
            tc=T[PH[row]]
            rhs=-(Qp(tc)*tc**k)if row not in (0,10)else 0
            assert close0(sum(B[row,j]*h[j]for j in range(12))-rhs)
    dT=mp.diag([T[i]for i in PH])
    for h in [mp.matrix([T[i]*(T[i]-1)*T[i]**k for i in PH])for k in range(4)]+[rr]:
        out=B*h
        assert close0(out[10])
        assert all(close0(q[0])for q in (s*h,ds[0]*dT*out,ds[1]*out,s*out))
    h7=mp.matrix([T[i]*(T[i]-1)*T[i]**4 for i in PH]);assert close0((s*h7)[0])
    print("All grouped order-twelve one-layer marks, six rough moments and genuine rank-two third-primitive transfers.")
    @lru_cache(None)
    def actual(t):
        w=[mp.mpf(1)]*19
        for q in t:
            h,k=actual(q),n(q)
            w=[w[i]*k*sum(A[i,j]*h[j]for j in range(i))for i in range(19)]
        return w
    ct=0
    for j in range(1,10):
        for t in trees(j):
            assert close0(sum(b[i]*actual(t)[i]for i in range(19))-mp.mpf(1)/j)
            ct+=1
    assert ct==486
    assert all(close0(actual(t)[7]-actual(t)[17])for j in range(1,8)for t in trees(j))
    assert any(live(actual(t)[7]-actual(t)[17])for t in trees(8))
    t=()
    for k in range(9):t=(t,)
    r=sum(b[i]*actual(t)[i]for i in range(19))-mp.mpf(1)/10
    assert mp.mpf("1.929")<r and r<mp.mpf("1.930")
    print("All 486 original rooted weights through order nine enclosed. Strict tenth-chain residual between 1.929 and 1.930.")
