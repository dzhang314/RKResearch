from sympy.polys.rings import ring
from sympy.polys.domains import GF
from sympy.polys.agca.extensions import FiniteExtension
from sympy import Poly, symbols
from sympy.polys.polyerrors import CoercionFailed, GeneratorsError
from sympy.polys.polyclasses import DMP

class Ext(FiniteExtension):
 def convert(self,f,base=None):
    if isinstance(f,self.dtype):
        if f.ext==self:return f
        if f.ext==self.domain:return self.dtype(DMP.from_list([f],0,self.domain),self)
    try:return super().convert(f,base)
    except GeneratorsError as e:raise CoercionFailed(str(e)) from e
 def new(self,arg):return self.convert(arg)
 def quo(self,a,b):return a/b
 exquo=quo

def pgcd(a,b):
 while b!=0:a,b=b,a%b
 return a.monic() if a!=0 else a

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def solve(M,rhs,one):
    n=len(M)
    aug=[list(row)+[rhs[i]] for i,row in enumerate(M)]
    for j in range(n):
        for idx in range(j,n):
            if aug[idx][j]==one-one:continue
            try:w=one/aug[idx][j];break
            except ZeroDivisionError:continue
        else:return None
        aug[j],aug[idx]=aug[idx],aug[j]
        aug[j]=[w*v for v in aug[j]]
        for i in range(n):
            if i!=j:
                u=aug[i][j]
                aug[i]=[a-u*b for a,b in zip(aug[i],aug[j])]
    return [r[-1] for r in aug]

def det(M,one):
    n=len(M)
    z=one-one
    dp=[z]*(1<<n)
    dp[0]=one
    for mask in range((1<<n)-1):
        if dp[mask]==z:continue
        row=M[mask.bit_count()]
        for j,a in enumerate(row):
            if mask&(1<<j)==0 and a!=z:
                sg=(-1 if (mask>>(j+1)).bit_count()%2 else 1)
                dp[mask|(1<<j)]+=sg*dp[mask]*a
    return dp[-1]

class Chart:
 def __init__(self,K,t,r,x10_input=None):
    self.K=K
    one=K.one
    f0=lambda n:K.convert(n)
    self.R,x=ring('x',K)
    self.x=x
    self.t=t
    s=self
    A,B=s.d5(2*t),s.d5(t)
    assert A!=K.zero and t!=K.zero and r not in (f0(0),f0(2))
    kappa=s.H0(r)/(3*A*s.f(r))
    F=s.H0(x)-3*A*kappa*s.f(x)
    Q=s.quo(F,x-r)
    assert Q.degree()==2 and Q[2,]!=K.zero
    a=4*Q[2,]/A
    Q=Q.monic()
    e,j=-Q.get((1,),K.zero),Q[0,]
    xi=(e-2)/j
    gam=20-8*e+3*j
    D=-3*x+(16*B-5*A)/A+12*kappa*(x-1)
    P=-4*s.d5(t*x)/(3*A)
    m=one/f0(3)+(A+4*B)*(x-2)/(3*A)+kappa*(x-1)*(x-2)
    N=s.quo(12*P+x**3*(3*x*x-15*x+20),x-2)
    assert N-s.f(x)*D==(x-1)*Q*a*(x-r)
    zeta=-(D(f0(2))+a*gam*(xi*r-1)/4)/(a*r*(1-2*xi))
    l=D.get((1,),K.zero)-a*zeta
    assert l!=K.zero
    pi=a*r*(gam/4-2*zeta)/l
    T=x*x-(2+xi*pi)*x+pi
    assert pgcd(Q,x*(x-1)*(x-2)).degree()==0
    assert pgcd(T,x*(x-1)*(x-2)*Q).degree()==0
    assert e*e-4*j!=K.zero and (2+xi*pi)**2-4*pi!=K.zero
    self.Q,self.T,self.D,self.N,self.P,self.m=Q,T,D,N,P,m
    zz=zeta*(x-2)+gam/4
    VT=s.rem((s.f(x)*zz+x*(x-1)*Q)*s.inv2(zz,T),T)
    WT=s.rem(P-m*VT,T)
    assert pgcd(s.rem(VT-s.f(x),T),T).degree()==0
    assert s.rem(WT-s.W(x,VT),T)==0
    self.VT,self.WT=VT,WT
    ht=f0(1);hi=f0(2)
    h1=(ht,ht,f0(0));h2=(hi,f0(-4),f0(0));hz=(hi,f0(0),-f0(4)/f0(3))
    self.oldbase=(h1,h2,hz)
    def fit0(fun):
        M=s.old_data_scalar(lambda u,v,w:s.bb(u,v))
        v=s.old_data_scalar(fun)
        fc=solve(M,v,one)
        assert fc is not None
        return fc
    self.fit0=fit0
    Fs=[fit0(f)for f in (lambda x,v,w:x**5,lambda x,v,w:x*x*v,lambda x,v,w:w)]
    drv=fit0(lambda x,v,w:(x-1)*v)
    assert dot(drv,s.gg(x,x))==s.W(x,x) and dot(drv,s.gg(x,x*x))==s.W(x,x*x)
    Dt=lambda u,v:(u-1)*v-dot(drv,s.bb(u,v))
    Gs=s.scalar_quad_interpolant(f0(0),f0(0),(x-2)*s.wh(x)*s.inv2(s.f(x),Q))
    K0=(x-2)*s.W(x,f0(0))
    K1=(x-2)*(s.W(x,f0(1))-s.W(x,f0(0)))-Gs
    self.K0,self.K1=K0,K1
    L0=[f0(-1),f0(3),f0(0)]
    tt=[lambda x,v:x**5,lambda x,v:x*x*v,s.W]
    ss=[lambda u:u**6/6,lambda u:u*0,lambda u:u*0]
    Arow=[];Brow=[];Erow=[];Frow=[];ell=[]
    for i in range(3):
        fi=Fs[i]
        def Vraw(u,v,w):return dot(fi,s.gg(u,v))-ss[i](u)-L0[i]*w
        P0=Vraw(*h1)
        P1=Vraw(*h2)/f0(-4)
        PR=Vraw(x,s.f(x),s.wh(x))*s.inv2(s.f(x),Q)
        PL=s.scalar_quad_interpolant(P0,P1,PR)
        b=lambda v:dot(fi,s.gg(x,v))-ss[i](x)-L0[i]*s.W(x,v)-v*PL
        E=lambda v:tt[i](x,v)-dot(fi,s.bb(x,v))-L0[i]*Dt(x,v)
        AA,BB=b(f0(0)),b(f0(1))-b(f0(0))
        EE,FF=E(f0(0)),E(f0(1))-E(f0(0))
        L=s.rem((AA+BB*VT)*s.inv2(K0+K1*VT,T),T)
        assert L.degree()<=0
        Arow.append(AA);Brow.append(BB);Erow.append(EE);Frow.append(FF);ell.append(L.get((0,),K.zero))
    self.AA,self.BB,self.EE,self.FF,self.ell=Arow,Brow,Erow,Frow,ell
    self.R0=s.scalar_quad_interpolant(f0(1),f0(-4),s.f(x))
    self.R1=s.scalar_quad_interpolant(f0(0),f0(0),3*x*s.wh(x)*s.inv2(s.f(x),Q)/2)
    self.R2=s.scalar_quad_interpolant(f0(0),f0(0),-(x-2)*s.wh(x)*s.inv2(s.f(x),Q))
    b=s.rem(VT*VT-VT*s.R0,T)
    col1=s.rem(VT*s.R1-3*x*WT/2,T)
    col2=s.rem(VT*s.R2+(x-2)*WT,T)
    pars=solve(list(map(list,zip(s.coe2(col1),s.coe2(col2)))),s.coe2(b),one)
    assert pars is not None
    k,u=pars
    assert k!=f0(-4)
    self.k=k
    self.Rr=s.R0+k*s.R1+u*s.R2
    self.qq=-3*k*x/2+u*(x-2)
    Rrows=s.init_rows([])
    cut=(x-1)*(x-2)**2*Q*T
    q10=s.quo(det(Rrows,s.R.one),cut)
    assert q10.degree()==2
    if x10_input is None:
        gs=q10
        for i in range(4):
            rows=[Rrows[j]for j in range(4)if i!=j]
            H,Delta=s.head_minor(rows)
            gs=pgcd(gs,s.quo(s.square(H,Delta),cut))
        assert gs.degree()==1
        x10=-gs.get((0,),K.zero)/gs[1,]
    else:
        x10=x10_input
        assert q10(x10)==K.zero
    vals=s.solve_rows(Rrows[:3],x10)
    assert vals is not None and s.row_check(Rrows,vals,x10)
    v10=vals[0]
    w10=P(x10)-m(x10)*v10
    assert s.square(s.R(v10),s.R.one)(x10)==K.zero
    self.x10,self.v10,self.w10=x10,v10,w10
    self.tau10=vals[1:]
    R11=s.init_rows([(x10,v10,w10)])
    norm=[]
    for row in R11:
        norm.append([s.quo(row[0],x-2),*row[1:-1],s.quo(row[-1],x-2)])
    H,Delta=s.head_minor(norm)
    assert H.degree()==5 and Delta.degree()==2 and pgcd(H,Delta).degree()==0
    self.old11=(x-1)*Q*T*(x-x10)
    U=s.quo(s.square(H,Delta),s.old11)
    assert U.degree()==4
    self.U=U.monic()
    self.rows11=norm
    self.D11,self.H11=Delta,H

 def quo(self,p,q):
    out,rem=divmod(p,q)
    assert rem==0
    return out
 def rem(self,p,q):
    return self.R(p)%q
 def coe2(self,a):
    return [a.get((j,),self.K.zero)for j in range(2)]
 def inv2(self,v,q):
    a,b=self.coe2(self.rem(v,q))
    s,t=q.get((1,),self.K.zero),q.get((0,),self.K.zero)
    d=a*a-s*a*b+t*b*b
    assert d!=self.K.zero
    return (a-s*b-b*self.x)/d
 def scalar_quad_interpolant(self,y,z,F):
    x,Q=self.x,self.Q
    l=y+(z-y)*(x-1)
    M=(x-1)*(x-2)
    return l+M*self.rem((F-l)*self.inv2(M,Q),Q)
 @staticmethod
 def bb(x,v):return [x,x*x,x**3,v,x**4+(x-1)*v/5]
 @staticmethod
 def gg(x,v):return [(x*x-v)/2,(x**3-v)/3,(x**4+(x-2)*v)/4,(1-x)*v,(x**5+v*(x*x+x-3))/5]
 @staticmethod
 def f(x):return x*x*(2-x)
 @staticmethod
 def wh(x):return x*x*(x-1)*(3*x-7)/3
 @staticmethod
 def W(x,V):return (-x**3*(3*x*x-15*x+20)+(14-3*x*x-3*x)*V)/12
 @staticmethod
 def db(x,h):return 5*(x-2)*(h-Chart.f(x))/4
 @staticmethod
 def d5(u):return 132*u**5-330*u**4+300*u**3-120*u*u+20*u-1
 def H0(self,x):
    t=self.t
    return 2+(3-40*t)*x-2*(4752*t**5-5280*t**4+1800*t**3-240*t*t+1)*x*x-528*t**5*x**3
 def old_data_scalar(self,fun,physical=False):
    if physical:
        h1,h2,_=self.oldbase
        k=self.k
        hz=(self.K(2),k,-(k+4)/3)
        base=(h1,h2,hz)
    else:
        base=self.oldbase
    x=self.x
    out=[fun(*v)for v in base]
    hp=fun(x,self.f(x),self.wh(x))
    if isinstance(hp,list):
        out.extend(list(map(list,zip(*[self.coe2(self.rem(q,self.Q))for q in hp]))))
    else:
        out.extend(self.coe2(self.rem(hp,self.Q)))
    return out
 def init_rows(self,E):
    s=self;x=self.x
    out=[]
    for i in range(3):
        ell=s.ell[i]
        coeff=lambda u,v,w:s.EE[i](u)+s.FF[i](u)*v+(w-s.W(u,v)if i==2 else self.K.zero)
        c=s.coe2(s.rem(s.EE[i]+s.FF[i]*s.VT+(s.WT-s.W(x,s.VT) if i==2 else self.K.zero),s.T))
        out.append([s.BB[i]-ell*s.K1+ell*(x-2)**2*s.D/12,*map(s.R,c),
                    *[s.R(coeff(*a))for a in E],s.AA[i]-ell*s.K0-ell*(x-2)**2*s.N/12])
    mb=s.coe2(s.rem(12*s.db(x,s.VT),s.T))
    out.append([(x-2)*s.D,*map(s.R,mb),*[s.R(12*s.db(a,v))for a,v,w in E],-(x-2)*s.N])
    return out
 def head_minor(self,rows):
    dd=det([r[:-1]for r in rows],self.R.one)
    hh=det([[-r[-1],*r[1:-1]]for r in rows],self.R.one)
    return hh,dd
 def square(self,H,D):
    return H*H-H*D*self.Rr-self.qq*D*(self.P*D-self.m*H)
 def solve_rows(self,rows,x):
    return solve([[a(x)for a in r[:-1]]for r in rows],[-r[-1](x)for r in rows],self.K.one)
 def row_check(self,rows,v,x):
    return all(sum(a(x)*b for a,b in zip(r[:-1],v))+r[-1](x)==self.K.zero for r in rows)
 def phi(self,x):
    z=self.t*x
    return 132*z**7/7-330*z**6/6+300*z**5/5-120*z**4/4+20*z**3/3-z**2/2
 def stage12(self,x11):
    s=self;x=s.x
    assert s.U(x11)==s.K.zero and s.D11(x11)!=s.K.zero
    v11t=s.solve_rows(s.rows11,x11)
    assert v11t is not None and v11t[0]==s.H11(x11)/s.D11(x11)
    v11=v11t[0]
    t11=[(x11-2)*a for a in v11t[1:]]
    w11=s.P(x11)-s.m(x11)*v11
    Da=s.coe2(s.rem(s.db(x,s.VT),s.T))
    assert w11==s.W(x11,v11)+dot(Da,t11[:2])+s.db(s.x10,s.v10)*t11[2]
    assert s.square(s.R(v11),s.R.one)(x11)==s.K.zero
    extras=[(s.x10,s.v10,s.w10),(x11,v11,w11)]
    mat12=s.init_rows(extras)
    feature=lambda x,v,w:[v*x**j for j in range(5)]+[w*x**j for j in range(3)]+[s.phi(x)]
    gv=s.old_data_scalar(feature,physical=True)
    gv.extend(list(map(list,zip(*[s.coe2(s.rem(p,s.T))for p in feature(x,s.VT,s.WT)]))))
    gv.extend(feature(*a)for a in extras)
    for i,Tk in enumerate((lambda x,v,w:x**6,lambda x,v,w:x**3*v,lambda x,v,w:x*w)):
        f0=s.fit0(Tk)
        ig=lambda x,v:dot(f0,s.gg(x,v))
        st=lambda x:x**7/7 if i==0 else x*0
        Dt=lambda x,v,w:Tk(x,v,w)-dot(f0,s.bb(x,v))
        da=s.coe2(s.rem(Dt(x,s.VT,s.WT),s.T))
        db=[Dt(*a)for a in extras]
        row=lambda x,v,w:ig(x,v)-st(x)
        rhs=s.old_data_scalar(row,physical=True)
        rhs.extend(s.coe2(s.rem(row(x,s.VT,s.WT),s.T)))
        rhs.extend((row(*extras[0])+dot(da,s.tau10),row(*extras[1])+dot(da,t11[:2])+db[0]*t11[2]))
        cf=solve(gv,rhs,s.K.one)
        assert cf is not None
        pp,qq,kk=s.R.from_dict({(i,):a for i,a in enumerate(cf[:5])}),s.R.from_dict({(i,):a for i,a in enumerate(cf[5:8])}),cf[8]
        mat12.append([ig(x,s.K.one)-ig(x,s.K.zero)-pp+s.m*qq,*map(s.R,da+db),ig(x,s.K.zero)-st(x)-s.P*qq-kk*s.phi(x)])
    cut=(x-2)**2*s.old11*(x-x11)
    b12=s.quo(det([a for i,a in enumerate(mat12)if i!=4],s.R.one),cut)
    assert b12.degree()==2
    out=[]
    for rr in mat12[4:]:
        H,D=s.head_minor(mat12[:4]+[rr])
        out.append(s.quo(s.square(H,D),cut))
    return b12.monic(),out


def norm_ext(y):
    K=y.ext;ground=K.domain
    cols=[]
    for b in K.basis:
        v=(b*y).rep.to_list()
        cols.append(list(reversed(v))+[ground.zero]*(K.rank-len(v)))
    return det(list(zip(*cols)),ground.one)

from pathlib import Path
from hashlib import sha256
from contextlib import redirect_stdout
from io import StringIO

base=Path(__file__).resolve().parent.parent
old=base/'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-generic-finite-scales'/'replay.py'
assert sha256((old.parent/'SHA256SUMS').read_bytes()).hexdigest()=='7452359a978a0ffa796766fa828603f42c67e7065e08f25fd7b9268b2109e5d9'
assert sha256(old.read_bytes()).hexdigest()=='60832ed403fee3b42f985bf6d50b88ed2a128916cf5ec74596a08aeb426ea9c3'
src=old.read_text().split('guard.update(D_at_late=',1)
assert len(src)==2
g={'__file__':str(old)}
with redirect_stdout(StringIO()):
 exec(compile(src[0],str(old),'exec'),g)
p,tt,rr=23,22,6
def val(poly):
 return sum(int(z)*pow(tt,int(i),p)*pow(rr,int(j),p)
            for (i,j),z in poly.to_dict().items())%p
assert val(g['Fcurve'])==0
U0,U1=g['sqrs'][0][0],g['sqrs'][0][1]
assert val(U0.d)!=0 and val(U1.d)!=0 and val(U1.n)!=0
x10=(-val(U0.n)*val(U1.d)*pow(val(U0.d)*val(U1.n)%p,-1,p))%p
assert x10==20
K=GF(p)
C=Chart(K,K(tt),K(rr),K(x10))
u=Poly.from_dict(C.U.to_dict(),(symbols('z11'),),domain=K)
assert C.U==C.R.from_dict({(i,):K(a)for i,a in enumerate([12,8,7,12,1])})
assert C.U.gcd(C.U.diff(C.x)).degree()==0
# No split of either old quadratic or of u is used for these checks.
L=Ext(u)
A=Chart(L,L(tt),L(rr),L(x10))
assert all(A.U.get((i,),L.zero)==L(int(C.U.get((i,),K.zero)))for i in range(5))
D,qrows=A.stage12(L.generator)
vals=[]
for R0 in qrows:
 a,b=A.coe2(R0 % D)
 z=a*a-a*b*D.get((1,),L.zero)+b*b*D[0,]
 vals.append(int(norm_ext(z)))
assert vals==[11,20,20]
# Independently recover the stage-ten moment coordinates using only the
# true combined moment and the lower marker, once its head is given.
d=A.rem(A.db(A.x,A.VT),A.T)
D0=A.coe2(d)
D1=A.coe2(A.rem(A.x*d,A.T))
b=(A.x10-2)*(A.N(A.x10)-A.D(A.x10)*A.v10)/12
assert solve([D0,D1],[b,A.x10*b],L.one)==A.tau10
print('regular F witness (23,22,6): symmetric tenth residue 20 and one monic degree-four eleventh algebra')
print('three original twelfth square projections have exact residue norms 11, 20, 20; tenth moments checked')
print('guarded characteristic-zero regular intersection: three degree-four multiplication determinants and their mixed rank conditions')

# Check every geometric point of a full residue fibre, not just the
# rational r values. Each monic irreducible factor represents an orbit.
from flint import fmpz_mod_poly_ctx
p,tt=37,21
M=fmpz_mod_poly_ctx(p)
Fcoeff=g['Fcurve'].to_dict()
Fr=M([sum(int(Fcoeff.get((i,j),0))*pow(tt,i,p)for i in range(127))for j in range(37)])
assert Fr.degree()==36 and Fr.gcd(Fr.derivative()).degree()==0
factors=Fr.factor()[1]
assert sorted((h.degree(),mult)for h,mult in factors)==[(4,1),(4,1),(4,1),(8,1),(16,1)]
D=GF(p)
for h,mult in factors:
 Kr=Ext(Poly.from_dict({(i,):int(z)for i,z in enumerate(h.coeffs())},(symbols('r0'),),domain=D))
 rt=Kr.generator
 tx=Kr(tt)
 def vk(poly):
    return sum((Kr(int(z))*tx**int(i)*rt**int(j)for (i,j),z in poly.to_dict().items()),Kr.zero)
 u0,u1=g['sqrs'][0][0],g['sqrs'][0][1]
 a,b,c,d=vk(u0.n),vk(u0.d),vk(u1.n),vk(u1.d)
 assert b!=Kr.zero and c!=Kr.zero and d!=Kr.zero
 x10=-a*d/(b*c)
 C=Chart(Kr,tx,rt,x10)
 U=Poly.from_dict(C.U.to_dict(),(symbols('z11'),),domain=Kr)
 L=Ext(U);B=Chart(L,L(tx),L(rt),L(x10))
 QQ,S=B.stage12(L.generator)
 for S0 in S:
    a,b=B.coe2(S0%QQ)
    y=norm_ext(a*a-a*b*QQ.get((1,),L.zero)+b*b*QQ[0,])
    assert y!=Kr.zero
print('complete (37,21) regular residue fibre: factor degrees 4,4,4,8,16, all 36 geometric r residues excluded')
