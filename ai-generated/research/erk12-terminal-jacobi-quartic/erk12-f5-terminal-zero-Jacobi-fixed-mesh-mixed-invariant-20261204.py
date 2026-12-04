
#!/usr/bin/env python3
"""Certified moving dense-three F5 signed mixed core, checked on original rooted trees."""
from functools import lru_cache
from math import prod
from itertools import combinations_with_replacement
import mpmath as mp
from fractions import Fraction
mp.mp.dps=157;mp.iv.dps=213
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


"""Common-factor Jacobi tail: solve actual 4th D3/N, 5th D4, and scalar interpolation together."""
def ev(poly,x):
    s=0
    for w in reversed(poly):s=s*x+w
    return s
def ipoly(nodes,values):
    c=[zero()]*len(nodes)
    for i,(x,y)in enumerate(zip(nodes,values)):
        q=pol(nodes[:i]+nodes[i+1:])
        v=y/prod(x-u for j,u in enumerate(nodes)if j!=i)
        c=[a+v*w for a,w in zip(c,q)]
    return c
def k(x):return ev([-1,20,-120,300,-330,132],x)
def dk(x):return ev([20,-240,900,-1320,660],x)
def p0(x):return (1-x)*k(x)
def bracket(x,y):return C.mpf([(scalar(x)).a,(scalar(y)).b])
def ibisect(f,l,r,n=450):
    l,r=Fraction(l),Fraction(r)
    u=f(bracket(l,l));v=f(bracket(r,r))
    assert nonzero(u) and nonzero(v) and (u>0)!=(v>0)
    z=u>0
    for j in range(n):
        m=(l+r)/2;w=f(bracket(m,m))
        if not nonzero(w):break
        if (w>0)==z:l=m
        else:r=m
    return bracket(l,r)
cY=[-824323,1921518,-2688883,1600528]
with mp.workdps(154):
    y0=mp.findroot(lambda x:ev(cY,x),mp.mpf(".99336"))
YBOX=None
def ynode():
    global YBOX
    if C is mp.iv:
        if YBOX is None:YBOX=ibisect(lambda u:ev(cY,u),".9933",".9934",540)
        return Jet(YBOX) if DIM else YBOX
    return Jet(y0) if DIM else y0
def sqrt(x):return Jet(C.sqrt(x.v),tuple(u/(2*C.sqrt(x.v))for u in x.d))if isinstance(x,Jet) else C.sqrt(x)
def jac(n,kap):
    a,b,x,zeta=map(real,['6/25','1/5','-1/12','20381/105220'])
    y=ynode();v,z,t=map(real,['.93','.84','.70'])
    s,r=n
    q0=real('1/2')
    u1=sqrt(33)*sqrt(15+2*sqrt(15))/66;u2=sqrt(33)*sqrt(15-2*sqrt(15))/66
    sig=[q0-u1,q0-u2,q0,q0+u2,q0+u1]
    f=lambda u:(u-zeta)**2*(u-kap)
    Lam=lambda u:-u*f(u)/k(u)
    b0=2*a*v/3;eta=v/(3*v-2*z)
    nv=v*v/(2*a);nz=z*z*(3*v-2*z)/(2*a*v)
    qv=nv*Lam(v)/(v*(v-zeta));qz=nz*Lam(z)/(z*(z-zeta))
    pn=lambda u:u*(u-zeta)*((u-z)*qv+(v-u)*qz)/(v-z)
    nval=lambda u:pn(u)/Lam(u)
    tar=[one(),a,b0]
    def pure(u,J,nj=None):
        mm=len(J)
        A=[[q**j for q in J]for j in range(mm)]
        rhs=[u**(j+1)/(j+1)-tar[j]*nval(u)for j in range(min(mm,3))]
        if mm==4:rhs.append(u**4/4+ev(nj,u)*u*(u-zeta)/Lam(u))
        return linsolve(A,rhs)
    T=[v,z,t];d3=[];r4=[]
    for j,u in enumerate(T):
        after=T[:j]+[zero()]
        w=pure(u,after)
        d3.append(dot([z0**3 for z0 in after],w)-u**4/4)
        r4.append(dot([z0**4 for z0 in after],w)-u**5/5)
    V=ipoly(T,[d*Lam(u)/(u*(u-zeta))for d,u in zip(d3,T)])
    pd=lambda u:u*(u-zeta)*ev(V,u)
    rho=d3[0]/nv;delta=(d3[1]/nz-rho)/(z-v)
    N_t=dot([nval(v),nval(z)],w[:2])
    gam=(N_t-eta*(t-v)*nval(t))/(d3[2]-(rho+delta*(t-v))*nval(t))
    ell=lambda u:(eta-gam*delta)*(u-v)-gam*rho
    NN=lambda u:ell(u)*nval(u)+gam*pd(u)/Lam(u)
    after=T+[zero()]
    w=pure(s,after,V)
    F4=dot([nval(u)for u in T],w)-NN(s)
    r4.append(dot([u**4 for u in after],w)-s**5/5)
    T4=T+[s]
    V4=ipoly(T4,[d*Lam(u)/(u*(u-zeta))for d,u in zip(r4,T4)])
    p4=lambda u:u*(u-zeta)*ev(V4,u)
    after=T4+[zero()]
    A=[[u**j for u in after]for j in range(4)]+[[nval(u)for u in T4]+[zero()]]
    rr=[r**(j+1)/(j+1)-tar[j]*nval(r)for j in range(3)]+[r**4/4+pd(r)/Lam(r),NN(r)]
    w=linsolve(A,rr)
    F5=dot([u**4 for u in after],w)-r**5/5-p4(r)/Lam(r)
    # Lobatto interpolation for the remaining monic quartic.
    Leg6=lambda u:ev([-5,0,105,0,-315,0,231],2*u-1)/16
    mb=[1/(42*Leg6(u)**2)for u in sig]
    literal=[b,x,y,v,z,t,s]
    Z=ipoly(sig,[f(u)/(m*(u-1)*dk(u)*prod(u-v for v in literal))for u,m in zip(sig,mb)])
    F6=ev(Z,r)/Z[-1]
    return [F4,F5,F6],locals()

def evj(x):
    global DIM
    DIM=3
    params=[Jet(t,tuple(scalar(i==j) for j in range(3)))for i,t in enumerate(x)]
    F,D=jac(params[1:],params[0])
    DIM=0
    return [u.v for u in F],[list(u.d)for u in F]

def global_base(T,L,la,d):
    N=len(T);zeta=d['zeta'];a=d['a'];b=T[1]
    pnu,p3,p4,normN,Lam=(d[k]for k in ('pn','pd','p4','NN','Lam'))
    nu=[zero()]+[w*pnu(t)/Lam(t)for w,t in zip(la[1:-1],T[1:-1])]+[zero()]
    d3=[zero()]+[w*p3(t)/Lam(t)for w,t in zip(la[1:-1],T[1:-1])]+[zero()]
    d4=[zero()]+[w*p4(t)/Lam(t)for w,t in zip(la[1:-1],T[1:-1])]+[zero()]
    N0=[zero()]+[w*normN(t)for w,t in zip(la[1:-1],T[1:-1])]+[zero()]
    h=lambda t,j:Kp(t)*t**j
    J0=lambda t,j:(1-t**(j+3))/(j+3)-(1-t**(j+2))/(j+2)
    n0=[zero()]+[nu[i]/la[i]for i in range(1,N)]
    target=lambda j,k:la[j]*T[j]**(k+1)/(k+1)+[-nu[j],-a*nu[j],-d['b0']*nu[j],d3[j],d4[j]][k]
    grd=[(4,11),(4,12),(5,12)]
    def make(free):
      W=[[zero()]*N for _ in T]
      for i in range(1,N):W[i][0]=la[i]*L[i]
      for j in range(4,N-1):
        H=[i for i in range(j+1,N)if (j,i)not in grd]
        G=[i for i in range(j+1,N)if (j,i)in grd]
        for i in G:W[i][j]=free[grd.index((j,i))]
        A=[[T[i]**q for i in H]for q in range(min(len(H),5))]
        R=[target(j,q)-sum(W[i][j]*T[i]**q for i in G)for q in range(min(len(H),5))]
        if len(H)==6:
           A.append([n0[i]for i in H])
           R.append(N0[j]-sum(W[i][j]*n0[i]for i in G))
        U=linsolve(A,R)
        for i,w in zip(H,U):W[i][j]=w
      for i in range(2,N):
        H=range(1,min(i,4))
        A=[[h(T[j],k)for j in H]for k in range(len(H))]
        R=[la[i]*(J0(T[i],k)-L[i]*J0(b,k)/L[1])-sum(W[i][j]*h(T[j],k)for j in range(4,i))
          for k in range(len(H))]
        for j,w in zip(H,linsolve(A,R)):W[i][j]=w
      return W
    # Three raw independent size-six input modes, modulo the already paid V5.
    J=[-t**3/3+t*t/2-real('1/6')for t in T]
    Hhat=[Kp(t)*t**3 for t in T]
    VV=[Hhat,J,L]
    cross=lambda W,v:sum(L[i]*dot(W[i],v)for i in range(N))
    W0=make([zero()]*3)
    Wj=[make([one()if j==i else zero()for j in range(3)])for i in range(3)]
    G=[[cross(W,u)-cross(W0,u)for W in Wj]for u in VV]
    piv=max(((i,j)for i in range(3)for j in range(i+1,3)),
        key=lambda p:abs(float((G[0][p[0]]*G[1][p[1]]-G[0][p[1]]*G[1][p[0]]).mid)))
    F=linsolve([[v[j]for j in piv]for v in G[:2]],[-cross(W0,v)for v in VV[:2]])
    f=[zero()]*3
    for i,g in zip(piv,F):f[i]=g
    W=make(f)
    close=lambda u:0 in u and u.delta<real("1e-23")
    for i in range(1,N):
       for k in range(3):
          assert close(dot(W[i],[h(t,k)for t in T])-la[i]*(J0(T[i],k)+(h(a,k)-J0(b,k)/L[1])*L[i]))
    for j in range(N):
       for k in range(5):
          assert close(sum(T[i]**k*W[i][j]for i in range(N))-target(j,k)),(j,k)
       assert close(sum(n0[i]*W[i][j]for i in range(N))-N0[j])
    # The combined donor input V agrees with KP2 on the only five columns
    # on which a homogeneous solution can have nonzero entries. Its
    # weighted mixed read is therefore exactly independent of all choices.
    I=[1,2,3,4,5]
    R=linsolve([[Hhat[i],J[i],*[-h(T[i],j)for j in range(3)]]for i in I],[-L[i]for i in I])
    inv=[L[i]+R[0]*Hhat[i]+R[1]*J[i]for i in range(N)]
    Rv=cross(W,inv)
    assert close(cross(W,Hhat)) and close(cross(W,J)) and nonzero(Rv)
    assert close(Rv-cross(W,L)) and close(cross(W0,inv)-Rv)
    print('Full literal D0…D4 and N; short-six and affine-six mixed directions paid; invariant third mixed read',Rv,flush=True)
    return W,nu,inv
def original(T,L,la,W,nu,origin,a):
    D0=[[1,0,0,0,0],[-3,2,2,1,-2],[2,-2,-2,-1,3]]
    ua=[[sum(D0[k][j]*(1-t)**k for k in range(3))for j in range(5)]for t in T]
    ia=[[sum(D0[k][j]*(1-t)**(k+1)/(k+1)for k in range(3))for j in range(5)]for t in T]
    ids=list(range(5,17))+[18];N=len(T)
    B=[W[0]]+[[u/la[i]for u in W[i]]for i in range(1,N)]
    A=[[zero()]*19 for _ in range(19)]
    A[1][0]=A[2][1]=real('1/2');A[3][2]=one()
    A[4][:4]=list(map(real,['1/6','1/3','1/3','1/6']))
    for i in range(N):
       row=A[ids[i]]
       for j in range(5):row[j]=ia[i][j]-sum(B[i][k]*ua[k][j]for k in range(i))
       for j in range(i):row[ids[j]]=B[i][j]
    for j in range(5):A[17][j]=ia[0][j]+sum(nu[k]*ua[k][j]for k in range(N))
    for j in range(N-1):A[17][ids[j]]=-nu[j]
    s=-a/la[-1];A[18][17]=s;A[18][5]-=s
    sc=[origin]+[zero()]*4+[one()]+la[1:-1]+[-one(),la[-1]]
    c=[sum(v)for v in A]
    @lru_cache(None)
    def size(t):return 1+sum(map(size,t))
    @lru_cache(None)
    def tree(n):
       if n==1:return [()]
       U=[t for k in range(1,n)for t in tree(k)]
       def walk(i,r):
          if r==0:yield ()
          for j in range(i,len(U)):
              t=U[j];m=size(t)
              if m>r:break
              for u in walk(j,r-m):yield (t,)+u
       return list(walk(0,n-1))
    @lru_cache(None)
    def val(t):
       p=[one()]*19
       for u in t:
          q=val(u);p=[z*size(u)*dot(row,q)for z,row in zip(p,A)]
       return p
    @lru_cache(None)
    def classic(t):
       p=[one()]*19
       for u in t:
          q=classic(u);p=[z*dot(row,q)for z,row in zip(p,A)]
       return p
    @lru_cache(None)
    def g(t):return size(t)*prod(g(u)for u in t)
    close=lambda u:0 in u and u.delta<real("1e-23")
    counts=0
    for k in range(1,11):
       for t in tree(k):
          f=dot(sc,val(t))-real(Fraction(1,k));gg=g(t)*dot(sc,classic(t))-1
          assert close(f) and close(gg),(k,t,f,gg)
          counts+=1
    assert counts==1205
    a11=next((i,t,f)for i,t in enumerate(tree(11))if nonzero(f:=dot(sc,val(t))-real("1/11")))
    @lru_cache(None)
    def err(t):return [dot(row,val(t))-u**size(t)/size(t)for row,u in zip(A,c)]
    out=[]
    for t in tree(5):
       for u in tree(6):
          v=dot(sc,[a*b for a,b in zip(err(t),err(u))])
          if nonzero(v):out.append((t,u,v))
          else:assert close(v)
    assert out and len(out)<180 and all(any(size(t)>3 for t in u)for _,u,_ in out)
    print('Actual',counts,'original weights through ten; first failure size eleven',a11,flush=True)
    print('Literal original 5+6 products:',180-len(out),'paid of 180; every short size-six child is paid. First unmatched',out[0],flush=True)

def verify():
    global C
    start=list(map(real,['.8479150820935055','.08483031443485828','.2666135254472173']))
    F=lambda *x:mp.matrix(jac(x[1:],x[0])[0])
    J=lambda *x:mp.matrix(evj(x)[1])
    rt=mp.findroot(F,start,J=J,tol=mp.mpf('1e-140'),maxsteps=18)
    print('Root (cubic numerator zero, literal fourth donor, literal fifth donor)',*[mp.nstr(u,29)for u in rt],flush=True)
    M=J(*rt)**-1
    cn=[mp.nstr(u,130)for u in rt]
    M0=[[mp.nstr(u,128)for u in row]for row in M.tolist()]
    C=mp.iv
    del0=real('1e-98')
    B=[C.mpf([(real(t)-del0).a,(real(t)+del0).b])for t in cn]
    m0=C.matrix([[real(u)for u in v]for v in M0])
    g0=jac([real(u)for u in cn[1:]],real(cn[0]))[0]
    _,Jb=evj(B)
    d=C.eye(3)-m0*C.matrix(Jb);sl=max(sum(abs(v)for v in row)for row in d.tolist())
    n0=max(abs(v)for v in m0*C.matrix(g0))
    assert sl<real('1/100') and n0<del0/100
    print('Joint interval contraction',sl,n0,flush=True)
    ff,D=jac(B[1:],B[0])
    Z=D['Z']
    interval=[(".2665",".2668"),(".3362",".3366"),(".4926",".493"),(".791",".7915")]
    rz=[ibisect(lambda u:ev(Z,u),l,r,250)for l,r in interval]
    assert all(0 in B[2]-rz[0]for _ in [0])
    # The accepted root itself is the first of the isolated scalar quartic roots.
    T=[D['b'],D['x'],D['y'],*rz[1:],B[2],B[1],D['t'],D['z'],D['v']]
    assert all(nonzero(u-v)for i,u in enumerate(T)for v in T[:i])
    assert all(nonzero(u)and nonzero(u-1)and nonzero(u-D['zeta'])and nonzero(k(u))for u in T)
    f0=lambda u:D["f"](u)/Z[-1]
    L0=-D["b"]**2*(D["b"]-1)**2/(2*D["a"]*(D["a"]-1)*(2*D["a"]-1))
    coeff=L0*(D["b"]-D["zeta"])/p0(D["b"])
    l=[coeff*p0(u)/(u-D['zeta'])for u in T]
    w=[f0(u)/(p0(u)*prod(u-v for j,v in enumerate(T)if i!=j))for i,u in enumerate(T)]
    assert all(map(nonzero,w))
    w0=real('1/42')
    w1=1-w0-sum(w)
    assert nonzero(w1)
    close=lambda u:0 in u and u.delta<real("1e-24")
    assert all(close(sum(w*t**j*l for w,t,l in zip(w,T,l)))for j in range(7))
    assert all(close(sum(w*t**j*l*l for w,t,l in zip(w,T,l)))for j in range(2))
    print('All 11 real scalar honest clocks; nonzero terminal score 1/42 and exactly L_w=0.',flush=True)
    print('Earliest-to-latest honest labels:',*[float(u.mid)for u in T],flush=True)
    T0=[D['a'],*T,zero()];L0=[zero(),*l,zero()];lam=[zero(),*w,w0]
    ww,n0,_=global_base(T0,L0,lam,D)
    original(T0,L0,lam,ww,n0,w1,D['a'])
if __name__=="__main__":verify()
