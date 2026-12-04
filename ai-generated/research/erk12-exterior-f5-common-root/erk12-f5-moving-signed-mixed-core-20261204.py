
#!/usr/bin/env python3
"""Certified moving dense-three F5 signed mixed core, checked on original rooted trees."""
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
    nu=[p+x*q+q*(u-t)*(g[0]+g[1]*(u-real('1/2')))for p,q,u in zip(N0,N1,T)]
    NN=[eta*(s-v)*w for s,w in zip(T,nu)]
    Z=T[-5:-1];D=[]
    for j in range(N-5,N-1):
        q=T[j];J=range(j+1,N)
        A=[[T[i]**k for i in J]for k in range(min(3,len(J)))]
        r=[la[j]*q**(k+1)/(k+1)-nu[j]*target[k]for k in range(min(3,len(J)))]
        if len(J)==4:A.append([nu[i]/la[i]for i in J]);r.append(NN[j])
        w=linsolve(A,r)
        D.append((sum(T[i]**3*y for i,y in zip(J,w))-la[j]*q**4/4)/L[j])
    D3=[l*(sum(s*prod((u-x)/(z-x)for j,x in enumerate(Z)if i!=j)for i,(z,s)in enumerate(zip(Z,D)))
                +prod(u-t for t in Z)*(g[2]+g[3]*(u-real('1/2'))))for l,u in zip(L,T)]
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
    return locals()
def gates(x,p,base,inds,mode=0):
    mix=[real(u)for u in base]
    for j,k in enumerate(inds):mix[k]=x[j]
    if mode:
        # Full lane uses physical clock coordinates plus signed split and cofactor controls.
        a=mix[0];b=a+Kp(a)/(2*(2*a-1))+real('.04')*mix[19]
        g=[real(s)*y for s,y in zip(["1e-6","1e-5","1e-7","1e-6"],mix[14:18])]
        d=core(a,[b,*mix[1:11]],g,1)
        frees=[60,71,72];free=[3*u for u in mix[11:14]];rho=8*mix[18]
    else:
        a=real(p[0]);b=a+Kp(a)/(2*(2*a-1))+real('.04')*mix[0]
        g=[real(s)*y for s,y in zip(["1e-6","1e-5","1e-7","1e-6"],mix[1:5])]
        d=core(a,[b,*list(map(real,p[1:]))],g)
        frees=[49,59,60,68,70,71,72];free=[0]*6+[5*mix[5]];rho=8*mix[6]
    T,la,K,nu,R3=(d[k]for k in ('T','la','K','nu','D3'))
    M,rhs=d['M'],d['rhs'];cols=[i for i in range(len(IJ))if i not in frees]
    W=[[zero()]*N for i in range(N)]
    q=linsolve([[row[i]for i in cols]for row in M],[v-sum(row[i]*x for i,x in zip(frees,free))for row,v in zip(M,rhs)])
    for k,x in zip(cols+frees,q+free):i,j=IJ[k];W[i][j]=x
    l=[r[0]for r in W];u=[dot(r,K)for r in W]
    L=[zero()]+[l[i]/la[i]for i in range(1,N-1)]
    U=[zero()]+[u[i]/la[i]+T[i]**3/3-T[i]**2/2+real('1/6')for i in range(1,N-1)]
    G=[sum(w*x*x for w,x in zip(la,L))+rho*l[-1]*l[-1],
       sum(w*x*y for w,x,y in zip(la,L,U))+rho*l[-1]*u[-1]+l[-1]/6,
       sum(w*y*y for w,y in zip(la,U))+rho*u[-1]*u[-1]+u[-1]/3+d['la0'][0]/36]
    if mode:
        B=[W[0]]+[[s/la[i]for s in W[i]]for i in range(1,N-1)]+[[rho*s for s in W[-1]]]
        D4=[sum(T[i]**4*W[i][j]for i in range(N))-la[j]*T[j]**5/5 for j in range(N)]
        yL=[r[0]for r in B];yU=[dot(r,K)for r in B]
        zL=[dot(r,yL)for r in B];zU=[dot(r,yU)for r in B]
        tn=[t*w for t,w in zip(T,nu)]
        tr=[t*w for t,w in zip(T,R3)]
        g0=[dot(tr,yL),dot([t*t*w for t,w in zip(T,nu)],yU),dot(tr,yU)]
        g1=[dot(tn,zL),dot(tn,zU),dot(R3,zL),dot(R3,zU),dot(D4,yL),dot(D4,yU)]
        G=g0+G+g1
    return G,d,W,rho
def evalj(x,p,base,inds,mode):
    global DIM
    DIM=len(x)
    xx=[Jet(t,tuple(scalar(1)if j==k else scalar(0) for k in range(DIM)))for j,t in enumerate(x)]
    G=gates(xx,p,base,inds,mode)[0]
    DIM=0
    return [z.v for z in G],[list(z.d)for z in G]

def certify(p,base,inds,mode=0):
    global C
    XX=[real(base[i])for i in inds]
    J=lambda *x:mp.matrix(evalj(x,p,base,inds,mode)[1])
    F=lambda *x:mp.matrix(gates(x,p,base,inds,mode)[0])
    z=mp.findroot(F,XX,J=J,tol=mp.mpf("1e-100"),maxsteps=30)
    print("Root center",*[mp.nstr(v,34)for v in z],flush=True)
    M=J(*z)**-1
    cn=[mp.nstr(t,97)for t in z]
    RI=[[mp.nstr(u,89)for u in row]for row in M.tolist()]
    C=mp.iv
    delta=real("1e-80")
    X=[C.mpf([(real(t)-delta).a,(real(t)+delta).b])for t in cn]
    F0=gates([real(t)for t in cn],p,base,inds,mode)[0]
    I,Jb=evalj(X,p,base,inds,mode)
    Rp=C.matrix([[real(t)for t in row]for row in RI])
    DD=C.eye(len(X))-Rp*C.matrix(Jb)
    lip=max(sum(abs(DD[i,j])for j in range(len(X)))for i in range(len(X)))
    n0=max(abs(v)for v in Rp*C.matrix(F0))
    print("Contraction",lip,"center correction",n0,flush=True)
    assert lip<real("1/10") and n0<delta/10
    G,d,W,rho=gates(X,p,base,inds,mode)
    close=lambda x:0 in x and x.delta<real("1e-18")
    assert all(map(close,G))
    assert nonzero(rho);assert all(map(nonzero,d["la"][1:]))
    return d,W,rho

@lru_cache(None)
def size(t):return 1+sum(map(size,t))
@lru_cache(None)
def tree(n):
    if n==1:return [()]
    V=[t for k in range(1,n)for t in tree(k)]
    def walk(i,r):
        if r==0:yield ()
        for j in range(i,len(V)):
            t=V[j];k=size(t)
            if k>r:break
            for u in walk(j,r-k):yield (t,)+u
    return list(walk(0,n-1))
@lru_cache(None)
def tgamma(t):return size(t)*prod(tgamma(ch)for ch in t)

def replay(d,W,rho,mode=0):
    T,la,K,Q,nu,R3=(d[k]for k in ('T','la','K','Q','nu','D3'))
    a=T[0];la=la[:-1]+[1/rho];H={**d}
    B=[W[0]]+[[x/la[i]for x in W[i]]for i in range(1,N)]
    def close(x):return 0 in x and x.delta<real('1e-18')
    def inside(x):return close(x)
    for j in range(N):
        dk=[sum(T[i]**k*W[i][j]for i in range(N))-la[j]*T[j]**(k+1)/(k+1) for k in range(4)]
        assert all(inside(x)for x in [dk[0]+nu[j],dk[1]+a*nu[j],dk[2]+d["b0"]*nu[j],dk[3]-R3[j],
                                      sum(nu[i]*B[i][j]for i in range(N))-d["NN"][j]])
    for i in range(1,N):
        assert inside(dot(B[i],d["H0"])+Q[i])
        assert inside(dot(B[i],d["H50"])+T[i]*Q[i])
    for k,h in [(4,[E,*d["H"][1:3],d["H"][3]] if mode else [E,*d["H"][1:3]]),(5,[E,K])]:
        for x in h:
            assert inside(sum(T[i]**k*dot(W[i],x)for i in range(N))-sum(w*t**(k+1)*z/(k+1)for w,t,z in zip(la,T,x)))
    # Certify the two Vandermonde-type recovery matrices, not just their sampled residuals.
    for k in (5,8):
        ts=T[-k:]
        M=[[t**j for t in ts]for j in range(4 if k==5 else 5)]
        M.append([nu[i]/la[i]for i in range(N-k,N)])
        if k==8:M.extend([[T[i]*nu[i]/la[i]for i in range(N-k,N)],[R3[i]/la[i]for i in range(N-k,N)]])
        gauss(M)
    assert nonzero(d["alpha"]),"The moved first honest placement must really free the grade-five contact"
    A=[[zero()]*19 for _ in range(19)]
    A[1][0]=A[2][1]=real('1/2');A[3][2]=one()
    A[4][:4]=list(map(real,['1/6','1/3','1/3','1/6']))
    D0=[[1,0,0,0,0],[-3,2,2,1,-2],[2,-2,-2,-1,3]]
    DD=[[sum(D0[k][j]*(1-t)**k for k in range(3))for j in range(5)]for t in T]
    II=[[sum(D0[k][j]*(1-t)**(k+1)/(k+1)for k in range(3))for j in range(5)]for t in T]
    ids=list(range(5,17))+[18]
    for i in range(N):
        row=A[ids[i]]
        for j in range(5):row[j]=II[i][j]-sum(B[i][k]*DD[k][j]for k in range(i))
        for j in range(i):row[ids[j]]=B[i][j]
    for j in range(5):A[17][j]=II[0][j]+sum(nu[k]*DD[k][j]for k in range(N))
    for j in range(N-1):A[17][ids[j]]=-nu[j]
    s=-a*rho;A[18][17]=s;A[18][5]-=s
    score=[d["la0"][1]]+[zero()]*3+[d["la0"][0]-la[-1],one()]+la[1:-1]+[-one(),la[-1]]
    clocks=[sum(r)for r in A]
    assert all(inside(dot(score,[t**j for t in clocks])-real(Fraction(1,j+1)))for j in range(13))
    @lru_cache(None)
    def norm(t):
        p=[one()]*19
        for ch in t:
            v=norm(ch);n=size(ch)
            p=[x*n*dot(row[:i],v)for i,(x,row)in enumerate(zip(p,A))]
        return p
    @lru_cache(None)
    def phi(t):
        p=[one()]*19
        for ch in t:
            v=phi(ch)
            p=[x*dot(row[:i],v)for i,(x,row)in enumerate(zip(p,A))]
        return p
    def both(t):
        x=dot(score,norm(t))-real(Fraction(1,size(t)))
        y=tgamma(t)*dot(score,phi(t))-1
        assert inside(y-size(t)*x),(size(t),x,y,y-size(t)*x)
        return inside(x) and inside(y)
    count10=0
    for n in range(1,11):
      for t in tree(n):
        assert both(t),(n,t,dot(score,norm(t))-real(Fraction(1,n)))
        count10+=1
    assert count10==1205
    vec=tree(5)
    pairs=list(combinations_with_replacement(vec,2))
    assert len(pairs)==45 and all(both(t)for t in pairs)
    # An input-size-five tree with five additional leaves is a literal marked source.
    marks=[tuple([()]*5+[t])for t in vec]
    assert all(both(t)for t in marks)
    n11=[(i,t,dot(score,norm(t))-real('1/11'))for i,t in enumerate(tree(11))if not both(t)]
    if mode:assert not n11,n11[:1]
    else:assert n11 and all(0 not in err for _,t,err in n11),n11[:1]
    print("All 1,205 original checks through ten; all 45 original 5+5 roots and all 9 marked size-five roots.",flush=True)
    print("Original order-eleven audit:",len(tree(11))-len(n11),"/",len(tree(11)),flush=True)
    if n11:print("First literal failure",n11[0],"largest",max(n11,key=lambda u:abs(float(u[2].mid))),flush=True)
    print("Terminal score",la[-1],"first honesty gauge",d["alpha"],flush=True)

if __name__=="__main__":
    p=[".239824891066151",".577608630711861",".931837791129720",".505551705910415",
       ".675269796296433",".857290949556188",".761814603772353",".049492073256088",
       ".151535400255295",".351786415909648",".260276680314074"]
    base=["-.104202576273915","-.170243788571652","-.157599163010561","-.032280696780533",
          ".167551097551257","1.732306863782654","-19.558402090324748"]
    d,W,rho=certify(p,base,[0,5,6])
    replay(d,W,rho)
