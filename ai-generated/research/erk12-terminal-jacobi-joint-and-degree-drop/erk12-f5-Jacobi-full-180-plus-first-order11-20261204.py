
#!/usr/bin/env python3
"""Certified full 180 and first order-eleven short mark on the same physical continuation."""
from functools import lru_cache
from math import prod
from itertools import combinations_with_replacement
import mpmath as mp
from fractions import Fraction
from functools import lru_cache
mp.mp.dps=176;mp.iv.dps=248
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
def jac(n,kap,xi=0,late=None,early=None):
    a,b,x,zeta=map(real,['6/25','1/5','-1/12','20381/105220'])
    y=ynode()
    if early is not None:b,x,y,zeta=early
    v,z,t=map(real,['.93','.84','.70']) if late is None else late
    s,r=n
    q0=real('1/2')
    u1=sqrt(33)*sqrt(15+2*sqrt(15))/66;u2=sqrt(33)*sqrt(15-2*sqrt(15))/66
    sig=[q0-u1,q0-u2,q0,q0+u2,q0+u1]
    f=lambda u:(u-zeta)**2*(u-kap)*(1+xi*u)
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

def global_base(T,L,la,d,witness=True,probe=False):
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
    if not witness:
       I=[1,2,3,4,5]
       R=linsolve([[Hhat[i],J[i],*[-h(T[i],j)for j in range(3)]]for i in I],[-L[i]for i in I])
       inv=[L[i]+R[0]*Hhat[i]+R[1]*J[i]for i in range(N)]
       return cross(W0,inv)
    Wj=[make([one()if j==i else zero()for j in range(3)])for i in range(3)]
    G=[[cross(W,u)-cross(W0,u)for W in Wj]for u in VV]

    # Keep both independent mixed controls and use the remaining genuine
    # linear coordinate for the ordinary size-six short single-error mark.
    shortmark=lambda W:sum(T[i]**5*dot(W[i],Hhat)for i in range(N))-sum(w*t**6*u/6 for w,t,u in zip(la,T,Hhat))
    AA=G[:2]+[[shortmark(W)-shortmark(W0)for W in Wj]]
    f=linsolve(AA,[-cross(W0,v)for v in VV[:2]]+[-shortmark(W0)])

    W=make(f)
    rd=lambda v:sum(d3[i]*dot(W[i],v)/la[i]for i in range(1,N))
    mark3=rd(Hhat)
    if probe:return mark3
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
    assert close(cross(W,Hhat)) and close(cross(W,J)) and close(Rv)
    assert close(Rv-cross(W,L)) and close(cross(W0,inv)-Rv)
    assert close(shortmark(W))
    fifth=lambda h:sum(T[i]**5*dot(W[i],h)for i in range(N))-sum(w*t**6*u/6 for w,t,u in zip(la,T,h))
    assert close(mark3)
    print('D3 B H also vanishes; this uses a new scalar shape, not a replacement control.',flush=True)
    g=lambda u:Kp(u)*(u*u-3*u+real("5/4"))
    be=g(a)-(J0(b,2)-3*J0(b,1)+real("5/4")*J0(b,0))/L[1]
    next11=-42*(rd(J)/4+5*be*rd(L))
    val=fifth(inv)
    assert close(val)
    jres=fifth(J)
    assert close(jres) and close(fifth(L))
    print('Both actual fifth-adjoint tail gates; D5(H), D5(EJK), D5(L) jointly zero.',flush=True)
    print('Full literal D0…D4 and N; all three 5+6 mixed directions paid.',flush=True)
    return W,nu,inv,mark3,next11
def original(T,L,la,W,nu,origin,a,mark3,next11):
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
    t95=((),(),(),(((),(),(),(),()),))
    assert close(dot(sc,val(t95))-real("1/11")-42*mark3) and close(dot(sc,val(t95))-real("1/11"))
    t106=((),(),(),((((),(),(),()),),))
    assert a11[1]==t106,(a11[:2],t106)
    assert close(a11[2]-next11)
    @lru_cache(None)
    def err(t):return [dot(row,val(t))-u**size(t)/size(t)for row,u in zip(A,c)]
    out=[]
    for t in tree(5):
       for u in tree(6):
          v=dot(sc,[a*b for a,b in zip(err(t),err(u))])
          if nonzero(v):out.append((t,u,v))
          else:assert close(v)
    assert not out,out[:1]
    pairs=[(v,u)for v in tree(5)for u in tree(6)]
    assert len(pairs)==180
    assert all(close(dot(sc,val(z))-real('1/12')) and close(g(z)*dot(sc,classic(z))-1)for z in pairs)
    print('All 180 full original 5+6 roots verified in both recursions.',flush=True)
    pass11=sum(close(dot(sc,val(q))-real('1/11')) and close(g(q)*dot(sc,classic(q))-1)for q in tree(11))
    assert pass11==1570
    print('Ordinary order-eleven conditions paid:',pass11,'/1842.',flush=True)
    assert a11[0]==106 and a11[2]>real('0.00016958448') and a11[2]<real('0.00016958449')
    print('First remaining size-eleven failure (index 106) in (0.00016958448,0.00016958449).',flush=True)
    print('All 180 literal size-five by size-six primitive-error products are zero.',flush=True)


def quad(args,pars=None,early=None):
    kap,s,r,z,u=args
    v,t,xi=map(real,['.93','.722','2']) if pars is None else pars
    F,d=jac([s,r],kap,xi,[v,z,t],early)
    tail=[u,r,s,d['t'],z,d['v']]
    a,ze,pn,p3,p4,Lam,f,N0=(d[k]for k in ('a','zeta','pn','pd','p4','Lam','f','NN'))
    sc=lambda x:pn(x)/Lam(x)
    fn=zero();f5=zero();col=[]
    for j,w in enumerate(tail):
       donors=tail[j+1:]
       its=donors+[zero()]
       m=len(its);n=sc(w)
       rhs=[w**(h+1)/(h+1)-nt*n for h,nt in enumerate([one(),a,d['b0']][:m])]
       if m>=4:rhs.append(w**4/4+p3(w)/Lam(w))
       if m>=5:rhs.append(w**5/5+p4(w)/Lam(w))
       A=[[x**i for x in its]for i in range(min(m,5))]
       if m==6:
          A.append([sc(x)for x in donors]+[zero()])
          rhs.append(N0(w))
       ff=linsolve(A,rhs)
       Pprime=prod(w-t for k,t in enumerate(tail)if j!=k)
       num=dot(ff,[p0(x)/(x-ze)for x in donors]+[zero()])
       fac=-f(w)/(k(w)*(w-ze)*Pprime)
       rr=dot(ff,[x**5 for x in its])-w**6/6
       fn+=fac*num
       f5+=fac*rr
       col.append((w,num,rr))
    d['fixed_cols']=col
    d['fifth_tail_gate']=f5
    return [*F,ev(d['Z'],u)/d['Z'][-1],fn],d

def reading(var):
    kap,s,r,z,u,m1,m2,v,t,xi,b,y=var
    x=-b/(2*(1+b));pb=p0(b);px=p0(x)
    r2=(3*b+2)**2*(5*b*b+4*b-4)/(16*(b-1)**3*(b+1)**5)
    ze=(r2*x*pb-b*px)/(r2*pb-px)
    R=lambda w:-(w-1)**2*(-30*b*b*w*w-40*b*b*w-20*b*b+24*b*w**3+3*b*w*w+2*b*w+b+24*w**3+18*w*w+12*w+6)/((b-1)**3*(b+1)*(2*b+3)*(3*b+2))
    ey=(R(y)*(y-ze)*pb-(b-ze)*p0(y))/((y-b)*(y-x)*(y-1))
    ff,d=quad([kap,s,r,z,u],[v,t,xi],[b,x,y,ze])
    Z=d['Z'];a=d['a']
    out=last_seven(d,m2)

    d.update({'m1':m1,'m2':m2,'u':u})
    return ff+[ev(Z,m)/Z[-1]for m in (m1,m2)]+[d['fifth_tail_gate'],ey,out],d
def last_seven(d,m):
    a,ze,pn,p3,p4,Lam,f,N0=(d[k]for k in ('a','zeta','pn','pd','p4','Lam','f','NN'))
    sc=lambda x:pn(x)/Lam(x)
    co=d['fixed_cols']
    rs=[x for x,_,_ in co];it=rs+[zero()]
    fac=[f(w)/(k(w)*(w-m)*(w-ze)*prod(w-u for j,u in enumerate(rs)if i!=j))
        for i,w in enumerate(rs)]
    nf=(m-d['kap'])*(1+d['xi']*m)
    Q=nf/(k(m)*prod(m-w for w in rs))
    l=(m-d['z'])*d['qv']+(d['v']-m)*d['qz']
    q0=-k(m)*l/(nf*(d['v']-d['z']))
    q3=-k(m)*ev(d['V'],m)/nf
    q4=-k(m)*ev(d['V4'],m)/nf
    qN=d['ell'](m)*q0+d['gam']*q3
    M=m-ze
    ln=[p0(t)/(t-ze)for t in rs]+[zero()]
    F=[[x**j for x in it]for j in range(5)]+[[sc(t)for t in rs]+[zero()],ln]
    tar=[M*m**(j+1)/(j+1)-d0*q0 for j,d0 in enumerate([one(),a,d['b0']])]
    tar += [M*m**4/4+q3,M*m**5/5+q4,qN,-sum(q*z for q,(_,z,_) in zip(fac,co))/Q]
    c=linsolve(F,tar)
    tailsecond=dot(c,[t**5 for t in it])-M*m**6/6
    return -(Q*tailsecond+sum(q*w for q,(_,z,w) in zip(fac,co)))

def project(q):
    v=real(".85212084140051744")
    F,d=reading([*q[:7],v,*q[7:]])
    Z=d['Z'];b=d['b'];a=d['a'];ze=d['zeta']
    T=[b,d['x'],d['y'],d['m1'],d['m2'],d['u'],q[2],q[1],d['t'],q[3],d['v']]
    w=[d['f'](u)/(Z[-1]*p0(u)*prod(u-v for j,v in enumerate(T)if i!=j))for i,u in enumerate(T)]
    q0=-b*b*(b-1)**2/(2*a*(a-1)*(2*a-1))
    L=[q0*(b-ze)/p0(b)*p0(u)/(u-ze)for u in T]
    mark=global_base([a,*T,zero()],[zero(),*L,zero()],[zero(),*w,real("1/42")],d,probe=True)
    return F+[mark],d
def grad(q):
    global DIM
    DIM=len(q)
    x=[Jet(v,tuple(scalar(i==j)for j in range(DIM)))for i,v in enumerate(q)]
    F,D=project(x)
    DIM=0
    return [u.v for u in F],[list(u.d)for u in F]
def verify():
    global C
    q=list(map(real,[".2113345017358997110658489",".08416868073014716877920563",".2775526247482069657569014",".8312469130448356288442261",".7853778101834343320076263",
              ".4797428854112480803400818",".300443434072957469591127",".8008197266102060435494242","-1.152003467650559562502504",".6829143710180077038052782","1.013236654421208836568308"]))
    G=lambda *x:C.matrix(project(x)[0])
    J=lambda *x:C.matrix(grad(x)[1])
    root=mp.findroot(G,q,J=J,tol=mp.mpf('1e-140'),maxsteps=24)
    print('Root center',*[mp.nstr(u,28)for u in root],flush=True)
    Ri=J(*root)**-1
    center=[mp.nstr(x,145)for x in root]
    R0=[[mp.nstr(x,135)for x in row]for row in Ri.tolist()]
    C=mp.iv
    dr=real("1e-98")
    G1=[C.mpf([(real(x)-dr).a,(real(x)+dr).b])for x in center]
    R=C.matrix([[real(x)for x in row]for row in R0])
    fix=G(*[real(t)for t in center])
    _,Jq=grad(G1)
    DD=C.eye(11)-R*C.matrix(Jq)
    m=max(sum(abs(x)for x in rw)for rw in DD.tolist())
    dd=max(abs(x)for x in R*fix)
    assert m<real('1e-43') and dd<real('1e-126')
    print('Eleven-variable simultaneous geometry, full fifth-tail, and D3 B H contraction certified.',flush=True)
    FF,d=project(G1);Z=d['Z']
    assert all(0 in v and v.delta<real("1e-23")for v in FF)
    T=[d['b'],d['x'],d['y'],d['m1'],d['m2'],d['u'],G1[2],G1[1],d['t'],G1[3],d['v']]
    assert all(nonzero(u-v)for i,u in enumerate(T)for v in T[:i])
    assert all(nonzero(u)and nonzero(u-1)and nonzero(u-d['zeta'])and nonzero(k(u))for u in T)
    cap=d['a'];ze=d['zeta'];b=d['b']
    f=lambda t:d['f'](t)/Z[-1]
    L0=-b*b*(b-1)**2/(2*cap*(cap-1)*(2*cap-1))
    lam=[f(t)/(p0(t)*prod(t-u for j,u in enumerate(T)if i!=j))for i,t in enumerate(T)]
    L=[L0*(b-ze)/p0(b)*p0(t)/(t-ze)for t in T]
    lw=real("1/42");lo=1-lw-sum(lam)
    assert all(map(nonzero,lam+[lo]))
    close=lambda v:0 in v and v.delta<real("1e-23")
    for h in range(12):
       assert close(sum(w*t**h for w,t in zip(lam+[lo,lw],T+[one(),zero()]))-real(Fraction(1,h+1)))
    assert close(sum(w*t**12 for w,t in zip(lam+[lo,lw],T+[one(),zero()]))-
                 real("1/13")-real("1/9513504")+G1[8]/(132*Z[-1]))
    for h in range(7):assert close(sum(w*t**h*l for w,t,l in zip(lam,T,L)))
    for h in range(2):assert close(sum(w*t**h*l*l for w,t,l in zip(lam,T,L)))
    tt=[cap,*T,zero()];ll=[zero(),*L,zero()];wwt=[zero(),*lam,lw]
    ww,n0,_,mark3,next11=global_base(tt,ll,wwt,d)
    inds=list(range(5,12))
    Q=[d['f'](tt[j])/(k(tt[j])*prod(tt[j]-tt[i]for i in inds if i!=j))for j in inds]
    obs=[]
    for j in inds:
       obs.append(sum(tt[i]**5*ww[i][j]for i in range(j+1,len(tt)))/wwt[j]-tt[j]**6/6)
    full_second=-dot(Q,obs)
    assert close(full_second-(tt[5]-ze)*FF[9])
    original(tt,ll,wwt,ww,n0,lo,cap,mark3,next11)
if __name__=="__main__":verify()
