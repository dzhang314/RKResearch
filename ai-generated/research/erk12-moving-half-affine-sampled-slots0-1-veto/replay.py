"""Exact sampled affine nonunit pole exclusion in suffix slots 0 and 1."""
"""Exact causal obstruction to all repeated-unit positions in the fixed half-contact polynomial state lift."""

import sympy as S
X,t,y,w,d,u,v=S.symbols('X t y w d u v')
K=X*(X-S.Rational(1,4))*(X-S.Rational(1,2))
W=66*X**4-132*X**3+84*X**2-18*X+1
sig=S.Rational(-1,9513504)
def integ(p,k=0):return sum(co/S.Rational(ex[0]+k+1)for ex,co in S.Poly(S.expand(p),X).terms())
def IP(p):return sum(co*X**(ex[0]+1)/S.Rational(ex[0]+1)for ex,co in S.Poly(S.expand(p),X).terms())
def f(p,r,k=0):return integ((1-X)*p,r)+sig*S.Poly(S.expand(p),X).nth(11-r)*k
def lam(p,r):return f(K*p,r,1)
def R(p):return S.rem(S.expand(p),W,X)

from pathlib import Path
from os import environ
from hashlib import sha256
from runpy import run_path
from math import prod

Rdir=Path(environ.get('RK_RESEARCH_DIR','/tmp/rk-moving/ai-generated/research'))
src=Rdir/'erk12-twenty-f9-r4-radau-eleven'/'profiles.py'
assert sha256(src.read_bytes()).hexdigest()=='d5ccd2d94f75161bfcf4e0430e335f2e6eb42c89c4d67ae229a77f6d6ed69adb'
T=run_path(str(src))
ff,DD,_=T['front']()
fA=[[S.Rational(k)/2 for k in row]for row in ff]
dec=[sum(S.Rational(k)*2**j*X**j for j,k in enumerate(col))for col in zip(*DD,strict=True)]
er=lambda i:[S.Rational(i==j)for j in range(9)]
anchors=[(S.Rational(0),0),(S.Rational(1,4),8),(S.Rational(1,2),7)]
for a,i in anchors:
    assert [D.subs(X,a)for D in dec]==er(i)
    assert [IP(D).subs(X,a)for D in dec]==fA[i]+[0]*(9-i)
P=[]
for m in range(1,11):
    rv=[]
    for tau in T['levels'][m]:
        if any(T['size'](g)>5 for g in tau):continue
        # F_tau=(tau!/|tau|) Phi_tau and every forward row was scaled by 1/2.
        fv=[S.Rational(k)*S.Rational(T['fac'](tau),m*2**(m-1))for k in T['phi'](tau)]
        rv.append(S.Poly(X**(m-1)-sum(D*k for D,k in zip(dec,fv,strict=True)),X))
    if m<=5:assert all(not p for p in rv)
    else:
        P+=rv
        allowed=([K,K*(4*X-1)**2]if m==6 else [K*X**j for j in range(m-3)])
        def matrix(pp):
            return S.Matrix([[S.Poly(p,X).nth(j)for j in range(m)]for p in pp])
        assert matrix(P).rank()==len(allowed)==matrix(P+allowed).rank()
        print('original short-child cumulative span through',m,'dimension',len(allowed),flush=True)

Q0=S.Matrix([[lam(X**j,r)for j in range(4)]for r in range(4)]).inv()
AA=[sum(q*X**j for j,q in enumerate(Q0*S.Matrix([f(IP(K*X**i),r)for r in range(4)])))for i in range(5)]

assert all(lam(W*X**i,0)==0 for i in range(5))
assert [f(IP(h)*W,0)for h in (K,K*(4*X-1)**2)]==[0,0]
assert S.gcd(W,AA[0])==1
assert S.gcd(AA[0],16*AA[2]-8*AA[1]+AA[0])==1
print('Gaussian functional, nonzero quartic state, forced scalar error, and t exclusion',flush=True)



Utest=(X-t)*(X-y)
def source_poly(p):
    return sum(a*AA[j[0]]for j,a in S.Poly(S.expand(p),X).terms())
lhs=[S.Poly(S.expand(source_poly(p).subs(X,y)),t)for p in (Utest,X*Utest)]
lin_det=lhs[0].nth(0)*lhs[1].nth(1)-lhs[1].nth(0)*lhs[0].nth(1)
assert S.gcd(S.Poly(lin_det,y),S.Poly(W.subs(X,y),y)).degree()==0

rho=S.symbols('rho')
Wr=S.div(W,X-rho,X)[0]/66
Wx=S.Poly(W.subs(X,rho),rho,domain='QQ').monic()
assert Wx.is_irreducible
def remrho(p):
    return S.rem(S.expand(p),Wx.as_expr(),rho)
def rW(p):
    return remrho(S.rem(S.expand(p),Wr,X))
def rob(p,*vs):
    r=S.Poly(S.expand(p),*vs,rho).clear_denoms()[1].primitive()[1]
    return r.as_expr()
U=X**2-u*X+v
def vec(p):
    pp=S.Poly(p,X);return S.Matrix([pp.nth(i)for i in range(3)])
M=S.Matrix.hstack(*(vec(rW(U*X**i))for i in range(3)))
Madj=M.adjugate().applyfunc(remrho)
def znum(h):
    aa=sum(j*AA[e[0]]for e,j in S.Poly(S.expand(h),X).terms())
    return rW(sum(j*X**i for i,j in enumerate(Madj*vec(rW(aa)))))
Z0t=znum(U);Z1t=znum(X*U)
G4t=S.Poly(znum((4*X-1)**2-(4*t-1)**2),X).nth(2)
Z0=rob(Z0t.subs(X,w),u,v,w);Z1=rob(Z1t.subs(X,w),u,v,w)
G4=rob(G4t,t,u,v)
MV=remrho(M.det())
print('sampled z degree and det',[(S.total_degree(h),len(S.Poly(h,u,v,w,rho).terms()))for h in (Z0,Z1)],S.total_degree(MV),flush=True)


# t,y now mean the two nonpole early clocks a,b, in that order.
Unew=(X-rho)*(X-t)
J0=znum(Unew);J1=znum(X*Unew)
AT0=source_poly(Unew);AT1=source_poly(X*Unew)
PE0=remrho(AT0.subs(X,rho));PE1=remrho(AT1.subs(X,rho))
tx={u:t+y,v:t*y}
Z0t=rW(J0.subs(tx));Z1t=rW(J1.subs(tx))
D0=remrho(MV.subs(tx))
Zal=[remrho(z.subs(X,rho)*(rho-t)*(rho-y))for z in (Z0t,Z1t)]
E0=rob(remrho(Zal[0]*PE1-Zal[1]*PE0),t,y)
def redalgo(a):
    n,d=S.fraction(a);return remrho(n*S.invert(d,Wx.as_expr(),rho))
def remove(p,V,variable):
    num=0
    for _ in range(20):
        qb,rb=S.div(S.expand(p),V,variable)
        rb=remrho(rb)
        if rb!=0:break
        num+=1
        p=remrho(qb)
    assert num<20
    return p,num
# If b is another W root the two original H7 targets vanish there.
# They are linear in a; eliminate a and check coprimality over Q(rho).
Qy0=S.Poly(remrho(AT0.subs(X,y)),t)
Qy1=S.Poly(remrho(AT1.subs(X,y)),t)
QQ=S.Poly(remrho(Qy0.nth(0)*Qy1.nth(1)-Qy1.nth(0)*Qy0.nth(1)),y,domain=S.QQ.frac_field(rho))
Rr=S.Poly(Wr.subs(X,y),y,domain=S.QQ.frac_field(rho))
def gp(P,Q,xx):
    while not Q.is_zero:
        _,R=S.div(P,Q)
        R=S.Poly(sum(redalgo(k)*xx**ex[0]for ex,k in R.terms()),xx,domain=S.QQ.frac_field(rho))
        P,Q=Q,R
    return P.degree()
assert gp(QQ,Rr,y)==0
E0,k=remove(E0,Wr.subs(X,y),y)
E0,_=remove(E0,t-rho,t)
E0,_=remove(E0,y-rho,y)
E0=rob(E0,t,y)
print('shared early spike E degree',S.Poly(E0,t,y,rho).degree(t),S.Poly(E0,t,y,rho).degree(y),'Wr factors',k,flush=True)
def allpoly(j):
    hp=source_poly((4*X-1)**2-(4*(rho if j==0 else t)-1)**2)
    su=remrho(hp.subs(X,t)*Wr.subs(X,rho))
    ne=remrho(hp.subs(X,rho)*Wr.subs(X,t))
    den,tar=(su-ne,su)if j==0 else(ne-su,-su)
    GG=[]
    for A0,p0 in zip(Zal,[PE0,PE1],strict=True):
        h=remrho((tar-den)*A0+den*D0*p0)
        h,k1=remove(h,Wr.subs(X,t),t)
        h,k2=remove(h,Wr.subs(X,y),y)
        GG.append(rob(h,t,y))
    print('j, companion G0/G1 degrees:',j,[(S.Poly(g,t,y,rho).degree(t),S.Poly(g,t,y,rho).degree(y))for g in GG],flush=True)
    RR=[remrho(S.resultant(E0,g,y))for g in GG]
    ss=[S.Poly(r,t,domain=S.QQ.frac_field(rho))for r in RR]
    Gd=gp(*ss,t)
    # Use the first projection to avoid dividing by any polynomial lacking a proof of nonzero at the candidate.
    r,n1=remove(RR[0],Wr.subs(X,t),t)
    r,n2=remove(r,t-rho,t)
    Pt=rob(r,t)
    print('j, projections, gcd, removed, final:',j,[q.degree()for q in ss],Gd,n1,n2,S.Poly(Pt,t).degree(),flush=True)
    assert S.Poly(Pt,t).degree()==(12 if j==0 else 16)
    return Pt,GG
branch0=allpoly(0)
branch1=allpoly(1)
from flint import fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from functools import reduce
def rcoeff(q,fc):
    n,d=q.as_numer_denom()
    return fc(int(n))/fc(int(d))
def form(F,vars,zz,fc):
    po=S.Poly(F,*vars)
    zs=[[a**j for j in range(max(0,po.degree(v))+1)]for v,a in zip(vars,zz,strict=True)]
    return sum((rcoeff(c,fc)*reduce(lambda x,y:x*y,(k[i]for k,i in zip(zs,e,strict=True)),fc.one())for e,c in po.terms()),fc.zero())
def bpoly(F,xx,vars,zz,fc,pc,cache={}):
    K=(F,xx,vars)
    C=cache.get(K)
    if C is None:
        po=S.Poly(F,xx);C=[po.nth(i)for i in range(po.degree()+1)];cache[K]=C
    return pc([form(e,vars,zz,fc)for e in C])

class Quad:
    def __init__(self,a,b):
        self.a=a;self.b=b
    def __call__(self,a):
        if isinstance(a,E) and a.q is self:return a
        return E(self,a,self.a*0)
    def gen(self):return E(self,self.a*0,self.a*0+1)
class E:
    def __init__(self,q,x,y):
        self.q=q;self.x=x;self.y=y
    def __add__(self,t):
        z=self.q(t);return E(self.q,self.x+z.x,self.y+z.y)
    __radd__=__add__
    def __neg__(self):return E(self.q,-self.x,-self.y)
    def __sub__(self,t):return self+-self.q(t)
    def __rsub__(self,t):return self.q(t)+-self
    def __mul__(self,t):
        z=self.q(t);h=self.y*z.y;return E(self.q,self.x*z.x-self.q.b*h,self.x*z.y+self.y*z.x-self.q.a*h)
    __rmul__=__mul__
    def norm(self):return self.x*self.x-self.q.a*self.x*self.y+self.q.b*self.y*self.y
    def inv(self):
        n=self.norm()
        return E(self.q,(self.x-self.q.a*self.y)/n,-self.y/n)
    def __truediv__(self,t):return self*self.q(t).inv()
    def __rtruediv__(self,t):return self.q(t)*self.inv()
    def __pow__(self,n):
        assert n>=0
        if not n:return self.q(1)
        if n%2:return self*(self**(n-1))
        s=self**(n//2);return s*s
def norm(a):
    while isinstance(a,E):a=a.norm()
    return a
def polmul(a,b):
    out=[a[0]*0 for i in range(len(a)+len(b)-1)]
    for i,u0 in enumerate(a):
        for j,v0 in enumerate(b):out[i+j]=out[i+j]+u0*v0
    return out
def polyroot(rr):
    out=[rr[0]*0+1]
    for c0 in rr:out=polmul(out,[-c0,c0*0+1])
    return out
def ev(p,x):
    out=x*0
    for z0 in reversed(p):out=out*x+z0
    return out
def I(h,r=0):
    return sum((v/(i+1+r)for i,v in enumerate(h)),h[0]*0)
def det3(H):
    return H[0][0]*(H[1][1]*H[2][2]-H[1][2]*H[2][1])-H[0][1]*(H[1][0]*H[2][2]-H[1][2]*H[2][0])+H[0][2]*(H[1][0]*H[2][1]-H[1][1]*H[2][0])
def nums3(M,v0):
    return [det3([[v0[r]if i==j else M[r][i]for i in range(3)]for r in range(3)])for j in range(3)]
def branch(t0,y0,rh,fc,pc):
    H=pc.gen();Uk=(H-t0)*(H-y0)
    zv=(t0,y0,rh)
    z0=bpoly(Z0t,X,(t,y,rho),zv,fc,pc)
    z1=bpoly(Z1t,X,(t,y,rho),zv,fc,pc)
    Dz=form(D0,(t,y,rho),zv,fc)
    if Dz==0:return 'mod_U'
    zz=[z0/Dz,z1/Dz]
    p0=[form(P,(t,rho),(t0,rh),fc)for P in (PE0,PE1)]
    Qpol=[(Uk*z)(rh)for z in zz]
    Kco=[rcoeff(S.Poly(K,X).nth(j),fc)for j in range(4)]
    Kr=ev(Kco,rh);Aw=(1-rh)*Kr
    Wr0=bpoly(Wr,X,(rho,),(rh,),fc,pc)
    OM=sum((Wr0[i]*rcoeff(lam(X**i,0),fc)for i in range(3)),fc.zero())/Wr0(rh)
    j0=0 if Qpol[0]!=0 else 1
    if Qpol[j0]==0:return 'spike_free'
    Bsp=OM*(Qpol[j0]-p0[j0])/Qpol[j0]
    Dt=zz[1]-y0*zz[0]
    if Dt.degree()!=2:return 'lead_d'
    if Dt(fc.one())==0:return 'unit_d'
    DQ=Quad(Dt[1]/Dt[2],Dt[0]/Dt[2]);d=DQ.gen()
    Rh=DQ(rh);tt=DQ(t0);yy=DQ(y0)
    base=polyroot([tt,yy,d])
    T4=polyroot([tt,yy,Rh,d])
    L=[[rcoeff(lam(X**j,r),fc)for j in range(6)]for r in range(3)]
    J=[[rcoeff(f(IP(K*X**j),r),fc)for j in range(5)]for r in range(3)]
    MM=[[sum((base[j]*L[r][j+i]for j in range(4)),DQ(0)) - Bsp*Rh**(r+i)*ev(base,Rh)
        for i in range(3)]for r in range(3)]
    VV=[sum((T4[j]*J[r][j]for j in range(5)),DQ(0))for r in range(3)]
    R=nums3(MM,VV)
    if 0==norm(R[2]):return 'lead_e'
    if 0==norm(sum(R,DQ(0))):return 'unit_e'
    EQ=Quad(R[1]/R[2],R[0]/R[2]);e=EQ.gen()
    cc=[EQ(q)for q in (tt,yy,Rh,d)]+[e]
    QK=[EQ(DQ(x))for x in Kco]
    N8=polmul(QK,polyroot(cc))
    N9=polmul(N8,[EQ(DQ(-1)),EQ(DQ(1))])
    A0,A1,A2,A3=[I(N9,i)for i in range(4)]
    No=polmul(QK,polyroot([cc[0],cc[1],cc[3],cc[4],EQ(DQ(1))]))
    Q=EQ(Rh);A_E=EQ(DQ(Aw));bs=EQ(DQ(Bsp))
    C=bs*ev(No,Q)
    J0,J1,J2=[I(No,i)for i in range(3)]
    M0=-A1;M1=A0;P0=-C*Q+A_E*J1;P1=C-A_E*J0
    v0=-A2;v1=A_E*J2-C*Q*Q
    delta=M0*P1-M1*P0
    if 0==norm(delta):return 'scalar_det'
    su=(v0*P1-M1*v1)/delta;pr=(M0*v1-P0*v0)/delta
    sig=A3-su*A2+pr*A1
    GQ=Quad(-su,pr);g=GQ.gen();f0=GQ(su)-g
    HH=GQ(Q);F1=GQ(EQ(DQ(1)))
    kg=(GQ(A1)-f0*GQ(A0))*(F1-g)**2
    make=lambda A0,A1,A2,A3: (3*(A0-2*A1+A2),A0-3*A2+2*A3-2*GQ(sig))
    D,L=make(*(GQ(a)for a in (A0,A1,A2,A3)))
    F5=(g-HH)*(D*g-L)-(g-F1)*kg
    B=[I(N8,i)for i in range(5)]
    D,L=make(*(GQ(B[i+1])-f0*GQ(B[i])for i in range(4)))
    F6=(g-HH)*(D*g-L)-(g-F1)*kg
    return (nz(norm(F5)),nz(norm(F6)))

# Finite-field controls: a bare fq_default element is never used as a Boolean.
def nz(z): return z!=0
_ZF=fq_default_ctx(239,1)
assert nz(_ZF.zero()) is False and nz(_ZF.one()) is True
_ZQ=Quad(_ZF.one(),_ZF.one())
assert nz(norm(_ZQ(_ZF.zero()))) is False
assert nz(norm(_ZQ.gen())) is True
print('explicit finite-field zero and nonzero controls passed',flush=True)
def tryprime(p,j):
    Pt,GG=(branch0 if j==0 else branch1)
    pp=fmpz_mod_poly_ctx(p)
    RW=pp([1,-18,84,-132,66]);_,rp=RW.factor()
    if len(rp)!=4 or any(a.degree()!=1 or m!=1 for a,m in rp):return None
    pm=S.Poly(Pt,t)
    total=0;skips=0;outline=[]
    for aa,_ in rp:
        r0=-int(aa.monic()[0])%p
        Ft=pp([int(pm.nth(i).subs(rho,r0))for i in range(pm.degree()+1)])
        if Ft.degree()!=pm.degree():return ('lead_a',p,r0)
        _,facts=Ft.factor(); entries=[]
        assert sum(f.degree()*m for f,m in facts)==(12 if j==0 else 16)
        for ff,m in facts:
            fc=fq_default_ctx(modulus=ff.monic(),fq_type='FQ_NMOD');pc=fq_default_poly_ctx(fc);t0=fc.gen();rh=fc(r0)
            if ff.degree()==1:t0=fc(-int(ff.monic()[0]))
            pe=bpoly(E0,y,(t,rho),(t0,rh),fc,pc)
            g0=bpoly(GG[0],y,(t,rho),(t0,rh),fc,pc)
            g1=bpoly(GG[1],y,(t,rho),(t0,rh),fc,pc)
            if max(pe.degree()-S.Poly(E0,y).degree(),g0.degree()-S.Poly(GG[0],y).degree(),g1.degree()-S.Poly(GG[1],y).degree())!=0:
                return ('lead_b',p,r0,ff.degree())
            E1=pe.gcd(g0).gcd(g1)
            if E1.degree()==0:skips+=ff.degree();continue
            if E1.degree()!=1:return ('nonlin_b',p,r0,ff.degree(),E1.degree())
            y0=-E1[0]/E1[1]
            if rh in (t0,y0) or form(Wr.subs(X,t),(t,rho),(t0,rh),fc)==0 or form(Wr.subs(X,t),(t,rho),(y0,rh),fc)==0:return ('unbalanced',p,r0,ff.degree())
            if fc.one() in (t0,y0):return ('early_unit',p,r0,ff.degree())
            R=branch(t0,y0,rh,fc,pc)
            if R!=(True,True):return ('finish',p,r0,ff.degree(),R)
            entries.append(ff.degree());total+=ff.degree()
        outline.append((r0,sorted(entries)))
    assert (total,skips)==((40,4)if j==0 else(56,4))
    print('sampled first-position scopes both terminal shapes excluded',j,p,total,skips,sorted(outline),flush=True)
    return True
assert tryprime(239,0) is True
assert tryprime(239,1) is True
