#!/usr/bin/env python3
"""Exact number-field tableau and original rooted recursion for the rank-one first tap."""
from functools import lru_cache
from math import prod
import sympy as S
import mpmath as numeric
mp=numeric
numeric.mp.dps=160;numeric.iv.dps=150
interval_mode=False
pivot_plan=None
pivot_trace=[]
record_pivots=False
pivot_cursor=0
from sympy.polys.matrices import DomainMatrix
Q=S.Rational
X,z=S.symbols("X z")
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




PH=[0,1,2,0,1,3,4,5,6,0,1,2]
def val(x):return x.v if hasattr(x,"g") else x
def size(x):
    v=abs(val(x));return float(v.mid if hasattr(v,'mid') else v)
def live(x):
    v=val(x)
    return (not (0 in v))if interval_mode and hasattr(v,'mid') else v!=0
def den(x):
    assert live(x)
    return x
def dot(A,B):return sum(x*y for x,y in zip(A,B))
def scalar(x,p=None):
    if p is None:p=mp
    return p.mpf(int(S.numer(x)))/int(S.denom(x))
def poly(roots):
    p=[1]
    for t in roots:
        v=[0]*(len(p)+1)
        for i,b in enumerate(p):v[i]=v[i]-t*b;v[i+1]=v[i+1]+b
        p=v
    return p
def integ(p,j=0):
    # p always contains at least one element of the computation's scalar type.
    one=next((x*0+1 for x in p if hasattr(x,'g')or hasattr(x,'_mpf_')or hasattr(x,'_mpi_')),None)
    assert one is not None
    return sum((one*x)/(i+j+1)for i,x in enumerate(p))
def gauss(M,b):
    global pivot_cursor
    m=len(M);n=len(M[0])
    assert m<=n
    rows=[list(row)+[y] for row,y in zip(M,b)]
    chosen=[];allowed=list(range(n))
    for ii in range(m):
        if pivot_plan is None:
            i,j=max(((p,q)for p in range(ii,m)for q in allowed),key=lambda pq:size(rows[pq[0]][pq[1]]))
            if record_pivots:pivot_trace.append((i,j))
        else:
            i,j=pivot_plan[pivot_cursor];pivot_cursor+=1
            assert i>=ii and i<m and j in allowed
        rows[ii],rows[i]=rows[i],rows[ii]
        div=den(rows[ii][j]);rows[ii]=[z/div for z in rows[ii]]
        for k in range(m):
            if k==ii:continue
            mu=rows[k][j]
            rows[k]=[z-mu*y for z,y in zip(rows[k],rows[ii])]
        chosen.append(j);allowed.remove(j)
    zero=rows[0][-1]*0
    ans=[zero]*n
    for i,j in enumerate(chosen):ans[j]=rows[i][-1]
    return ans

def input_data(z):
    a,u,g,e,f=z
    zero=a*0;one=zero+1
    b=2*u
    pe=poly([zero,one,a,b,u,e,f,g])
    d=integ(pe,1)/den(integ(pe))
    T=[a,b,u,d,e,f,g]; tt=[T[k]for k in PH]
    K=lambda x:x*(x-one)
    Q=lambda x:K(x)**2
    qd=lambda x:2*K(x)*(2*x-one)
    A=[zero,one]+T
    ordinary=[integ(poly(A[:i]+A[i+1:]))/den(prod(x-y for j,y in enumerate(A)if j!=i))for i,x in enumerate(A)]
    L=ordinary[2:]
    for z in ordinary:den(z)
    ra=one/32;rb=one*27/1000
    bw=[ra,rb,L[2]/2,L[0],L[1],L[3],L[4],L[5],L[6],-ra,-rb,L[2]/2]
    m_a=Q(a);q=-Q(b)*(b-a)/den(m_a);m_b=den(Q(b)+q*qd(a))
    R=[m_a if i in (0,9) else (m_b if i in (1,10) else zero)for i in range(12)]
    MA=[[zero]*12 for _ in range(2)]
    for row,pair in zip(MA,((0,9),(1,10))):
        for j in pair:row[j]=one
    La=[one/den(K(x)*prod(x-y for j,y in enumerate(T)if i!=j))for i,x in enumerate(T)]
    sg=g*(g*g/3-(a+b)*g/2+a*b)
    chi=L[6]*sg/den(bw[11]*La[6]*(u-a)*(u-b))
    ell_a=bw[9]*a*(4*u-a)/den(2*u*bw[11]);ell_b=bw[10]*b/den(bw[11])
    V=[zero]*12
    for i,j in enumerate((3,4,2,5,6,7,8)):V[j]=chi*La[i]
    for i,j,x in ((0,9,ell_a),(1,10,ell_b)):V[i]-=x;V[j]+=x
    H=[[qd(x)for x in T],[x*qd(x)+Q(x)for x in T]]
    for j in range(5):
        H.append([K(x)*prod(x-y for y in T[:j+2])for x in T])
    Ha=[H[k][0]for k in range(2)]
    Hb=[H[k][1]for k in range(2)]
    uu=gauss([[Ha[k],Hb[k]]for k in range(2)],[-Q(u),-u*Q(u)])
    za=-a*(a*a/3-3*u*a/2+2*u*u);zb=-b**3/12
    mu=[V[i]/bw[i]for i in range(12)]
    d2=[za if i in (0,9)else(zb if i in (1,10)else zero)for i in range(12)]
    return locals()

def exact_core(z,aug=False):
    global pivot_cursor
    pivot_cursor=0
    dct=input_data(z)
    a,u,g,e,f,b,d,T,tt,zero,one,bw,q,R,H,Q,uu,za,zb,mu,V,L,d2,chi,MA,ordinary,ell_a,ell_b=(
        dct[k]for k in ('a','u','g','e','f','b','d','T','tt','zero','one','bw','q','R','H','Q','uu',
                      'za','zb','mu','V','L','d2','chi','MA','ordinary','ell_a','ell_b'))
    m_a,m_b=dct['m_a'],dct['m_b']
    G=[[zero]*12 for _ in range(7)]
    vv6=dot(V,[H[6][i]for i in PH])
    for k in (0,1):
        for i in range(12):
            if i in (0,9):ans=zero
            elif i in (1,10):ans=q*H[k][0]
            else:ans=-Q(tt[i])*tt[i]**k
            G[k][i]=bw[i]*ans
    def der_eq(h,degree):return dot(L,[t**(degree+1)*y/(degree+1)for t,y in zip(T,h)])
    CC=[]
    for k,inds in ((2,list(range(3,11))),(3,[6,7,8,9,10]),(4,[7,8,9,10]),(5,[8,9,10]),(6,[9,10])):
        degree=4 if k in (2,3)else (2 if k==6 else 3)
        M=[[tt[i]**j for i in inds]for j in range(degree)]
        target=[der_eq(H[k],j)for j in range(degree)]
        if k==6:
            G[k][11]=bw[11]*vv6
            target=[y-u**j*G[k][11]for j,y in enumerate(target)]
        if k in (2,4):
            M.append([mu[i]for i in inds]);target.append(zero)
        if k==2:
            M.append([mu[i]*tt[i]for i in inds]);target.append(zero)
        if k in (2,3):
            M.append([d2[i]for i in inds]);target.append(zero)
        CC.append((M,target,inds))
        for i,x in zip(inds,gauss(M,target)):G[k][i]=x
    gate1=dot(mu,G[3])
    gate2=dot([x*y for x,y in zip(mu,tt)],G[3])
    if not aug:return gate1,gate2
    def build(G2):
        GG=[row[:]for row in G];GG[2]=G2
        grp=[gauss(H,[GG[k][i]for k in range(7)])for i in range(12)]
        # Physical rough sums before division into literal donor taps.
        Y=[[zero]*12 for _ in range(2)]
        for i in (0,1,2,3):
            for j in range(2):Y[j][i]=grp[i][j]
        Y[1][4]=grp[4][1]
        for j in range(2):Y[j][11]=bw[11]*uu[j]
        locY=[(0,i)for i in range(4,11)]+[(1,i)for i in range(5,11)]
        MM=[];bb=[]
        def yreq(al,form):
            MM.append([al[j]*form[i]for j,i in locY])
            bb.append(-sum(al[j]*dot(Y[j],form)for j in range(2)))
        for k in range(2):
            al=[one if j==k else zero for j in range(2)]
            for j in range(3):yreq(al,[x**j for x in tt])
            yreq(al,mu)
        yreq([m_a,m_b],[x**3 for x in tt])
        yreq([m_a,m_b],[x*y for x,y in zip(tt,mu)])
        yreq([m_a,m_b],d2)
        for (k,i),x in zip(locY,gauss(MM,bb)):Y[k][i]=x
        W=[[zero]*12 for _ in range(12)]
        x_a=a*(4*u-a)/den(2*u)
        W[10][9]=bw[9]*(a-x_a);W[11][9]=bw[9]*x_a;W[11][10]=bw[10]*b
        for i in range(1,12):
            W[i][0]=Y[0][i]-W[i][9]
            W[i][1]=Y[1][i]-W[i][10]
            if i>3:W[i][3]=grp[i][0]-Y[0][i]
            if i>4:W[i][4]=grp[i][1]-Y[1][i]
            for r,j in ((2,2),(3,5),(4,6),(5,7),(6,8)):
                if j<i:W[i][j]=grp[i][r]
        B=[[x/y for x in row]for row,y in zip(W,bw)]
        return B,grp,W
    B0,_,_=build(G[2])
    s=[dot(V,[B0[i][j]for i in range(12)])for j in range(12)]
    M,target,inds=CC[0]
    x0=G[2][:]
    B,grp,W=build(x0)
    s=[dot(V,[B[i][j]for i in range(12)])for j in range(12)]
    pre=[dot(s,[B[i][j]for i in range(12)])for j in range(12)]
    gateH2=dot(pre,[H[2][i]for i in PH])
    gate3=dot(pre,[H[3][i]for i in PH])
    gate4=dot(pre,R)
    nuK=dct['La']
    sg0=sum(s[i]for i in range(12)if PH[i]==0)
    sg1=sum(s[i]for i in range(12)if PH[i]==1)
    alpha_a=sg0/den(chi*nuK[0]);alpha_b=sg1/den(chi*nuK[1])
    ka=(s[9]-alpha_a*V[9])/bw[9];kb=(s[10]-alpha_b*V[10])/bw[10]
    final_gate=ka*zb-kb*za
    dct['ell']=(ka,kb);dct['oldres']=(gateH2,gate3,gate4)
    return (gate1,gate2,final_gate), B,dct,W,grp,s,G,CC

def shape(a,u):
    if size(a)<1.e-4 or size(u)<1.e-4:raise ValueError("trivial branch")
    return u*a**3+(-36*u*u+37*u-10)*a*a+(96*u**3-72*u*u+6)*a-48*u**3+48*u*u-12*u
def all_gates(z):
    gates,*_=exact_core(z,True)
    return [shape(z[0],z[1])]+list(gates)
seeds=[
 ('.6210169336422444','.07240479638750708','.35317226686553055','.5266777594222558','.6790187265036753'),
 ('.618606619207445','.06486772034909136','.2888467047889745','.5843157030589378','.5015504381473475'),
 ('.6398101713850978','.1281138003776301','.121360307929866','.3365168189452382','.7398133814896938')
]
u_rational=Q(181,2500)
def fixed_coords(z):
    a,g,e,f=z
    u=a*0+scalar(u_rational)
    return [a,u,g,e,f]
def fixed_gates(z):return all_gates(fixed_coords(z))
def numroot(i=0):
    xs=[mp.mpf(t)for k,t in enumerate(seeds[i])if k!=1]
    return list(mp.findroot(lambda *z:fixed_gates(z),xs,tol=mp.mpf("1e-140"),maxsteps=60))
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

def jac(T):
    D=[Dual(t,tuple(int(i==j)for j in range(4)))for i,t in enumerate(T)]
    y=fixed_gates(D)
    return mp.matrix([z.v for z in y]),mp.matrix([z.g for z in y])
def certified_mesh():
    global mp,interval_mode,pivot_plan,record_pivots
    center=numroot(0)
    record_pivots=True
    fixed_gates(center)
    record_pivots=False
    pivot_plan=tuple(pivot_trace)
    _,J=jac(center)
    Y=((J)**-1).tolist()
    mid=[Q(numeric.nstr(t,125))for t in center]
    Y=[[Q(numeric.nstr(z,115))for z in row]for row in Y]
    rho=Q(1,10**94)
    mp=numeric.iv;interval_mode=True
    box=lambda lo,hi:mp.mpf([scalar(lo).a,scalar(hi).b])
    T=[box(x-rho,x+rho)for x in mid]
    F0,_=jac([scalar(x)for x in mid]);_,Jbox=jac(T)
    W=mp.matrix([[scalar(z)for z in row]for row in Y])
    U=mp.eye(4)-W*Jbox
    assert all(sum(abs(U[i,j])for j in range(4))<mp.mpf("0.01")for i in range(4))
    assert max(abs(z)for z in W*F0)<scalar(rho)/100
    Z=fixed_coords(T)
    W=exact_core(Z,True)[2]['T']
    assert all(0<t and t<1 for t in W)
    assert all(live(x-y)for i,x in enumerate(W)for y in W[:i])
    print("One unique local genuine root of the shape, two marked H6 gates, and the remaining contrast gate.")
    return Z




def tableau(z):
    gg,B,p,W,grp,s,G,CC=exact_core(z,True)
    c=[1-x for x in p['tt']]
    D=[[scalar(x,mp)for x in row]for row in D0.tolist()]
    DE=[[sum(D[k][j]*x**k for k in range(4))for j in range(7)]for x in c]
    A=[[mp.mpf(0)]*19 for _ in range(19)]
    for i in range(7):
        for j in range(i):A[i][j]=scalar(A0[i,j],mp)
    for i in range(12):
        for j in range(7):
            A[i+7][j]=sum(D[k][j]*c[i]**(k+1)/(k+1)for k in range(4))-sum(B[i][k]*DE[k][j]for k in range(i))
        for j in range(i):A[i+7][j+7]=B[i][j]
    score=[p['ordinary'][1]]+[mp.mpf(0)]*5+[p['ordinary'][0]]+p['bw']
    return A,score,B,p,gg,W,grp,s
def close(x,r="1e-58"):return ((0 in x and x.delta<mp.mpf(r))if interval_mode else abs(x)<mp.mpf(r))
def verify(z):
    A,b,B,p,gs,W,grp,s=tableau(z)
    V,rr,MA,tt,T,bw,H=[p[k]for k in ('V','R','MA','tt','T','bw','H')]
    assert live(p['q'])and live(p['m_a'])and live(p['m_b'])and live(p['chi'])
    assert all(live(x)for x in p['ordinary']+bw)
    assert all(close(x)for x in gs)
    assert live(sum((B[9][j]-B[0][j])*tt[j]*(tt[j]-1)for j in range(12))) or live(sum((B[9][j]-B[0][j])*tt[j]**4*(tt[j]-1)for j in range(12)))
    for i in range(12):assert close(B[11][i]-B[2][i]-V[i])
    cs=list(map(lambda x:scalar(x,mp),A0*S.ones(7,1)))+[1-x for x in tt]
    assert all(close(sum(A[i][:i])-cs[i])for i in range(19))
    assert all(A[i][j]==0 for i in range(19)for j in range(i,19))
    assert all(close(sum(b[i]*cs[i]**j for i in range(19))-mp.mpf(1)/(j+1))for j in range(10))
    delta=[[sum(tt[i]**j*W[i][k]for i in range(12))-bw[k]*tt[k]**(j+1)/(j+1)for k in range(12)]for j in range(5)]
    for j in (0,1):
        assert all(close(delta[j][k])for k in range(12)if k not in (2,11))
    for k in range(12):assert close(delta[1][k]-T[2]*delta[0][k]/2)
    for j in (0,1,2):
        for k in range(7):assert close(sum(delta[j][i]for i in range(12)if PH[i]==k))
    for h in MA:assert close(dot(delta[2],h))
    for j in range(4):
        h=[H[j][k]for k in PH]
        assert close(dot(delta[3],h))
    assert close(dot(delta[3],rr))
    assert all(close(dot(delta[4],[h[k]for k in PH]))for h in H[:2])
    eq=lambda h:[dot(row,h)for row in B]
    for h in [[z[i]for i in PH]for z in H[:4]]+[rr]:
        assert close(dot(delta[2],eq(h)))and close(dot([V[i]*tt[i]for i in range(12)],eq(h)))
        assert close(dot(s,eq(h)))
    for h in [[z[i]for i in PH]for z in H[:5]]+MA:
        assert close(dot(V,eq(h)))
    for h in [[z[i]for i in PH]for z in H[:6]]+MA:assert close(dot(V,h))
    print("Verified the physical adjoints, real rank-one incoming tap, live mixed difference, and all neutral transport modes.")
    @lru_cache(None)
    def actual(t):
        v=[mp.mpf(1)]*19
        for x in t:
            z0=actual(x);k=n(x)
            v=[v[i]*k*sum(A[i][j]*z0[j]for j in range(i))for i in range(19)]
        return v
    ct=0
    for k in range(1,11):
        for t in trees(k):
            v=actual(t)
            assert close(dot(b,v)-mp.mpf(1)/k), (k,t,dot(b,v)-mp.mpf(1)/k)
            if k<=9:assert close(v[9]-v[18])
            ct+=1
    assert ct==1205
    assert any(live(actual(t)[9]-actual(t)[18])for t in trees(10))
    t=()
    for j in range(10):t=(t,)
    err=dot(b,actual(t))-mp.mpf(1)/11
    assert mp.mpf("-14.90")<err and err<mp.mpf("-14.88")
    print("All 1,205 original rooted-tree elementary weights through ten; the neutral rows first separate at ten.")
    print("Original size-eleven chain residual:",err)
    print("Raw reflected nodes:",*[numeric.nstr(numeric.mp.make_mpf(x.mid._mpi_[0]),24)for x in T])
    print("All pooled raw weights are positive:",all(x>0 for x in p['L']))
    return err


a0,u0=S.symbols("a0 u0")
H0=lambda x:x*x*(1-x)**2
Qa=H0(a0)
Qb=H0(2*u0)*(1-(2*u0-a0)*2*(1-2*a0)/(a0*(1-a0)))
Z_a=-a0*(a0*a0/3-3*u0*a0/2+2*u0*u0)
Z_b=-2*u0**3/3
sh=u0*a0**3+(-36*u0*u0+37*u0-10)*a0*a0+(96*u0**3-72*u0*u0+6)*a0-48*u0**3+48*u0*u0-12*u0
assert S.factor(Z_a*Qb-Z_b*Qa-2*u0**2*(a0-2*u0)**2*sh/(3*(a0-1)))==0

if __name__=="__main__":
    z=certified_mesh()
    verify(z)
