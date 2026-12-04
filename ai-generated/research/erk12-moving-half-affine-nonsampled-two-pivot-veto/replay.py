"""Exact saturated obstruction on the union of both nonsampled affine pivot charts."""

import sympy as S
from fractions import Fraction
from flint import fmpz_poly, fmpq_poly, fmpz, fmpq
X,t,y,w,d,u,v=S.symbols('X t y w d u v')
K=X*(X-S.Rational(1,4))*(X-S.Rational(1,2))
W=66*X**4-132*X**3+84*X**2-18*X+1
sig=S.Rational(-1,9513504)
def integ(p,k=0):return sum(co/S.Rational(ex[0]+k+1)for ex,co in S.Poly(S.expand(p),X).terms())
def IP(p):return sum(co*X**(ex[0]+1)/S.Rational(ex[0]+1)for ex,co in S.Poly(S.expand(p),X).terms())
def f(p,r,k=0):return integ((1-X)*p,r)+sig*S.Poly(S.expand(p),X).nth(11-r)*k
def lam(p,r):return f(K*p,r,1)
def R(p):return S.rem(S.expand(p),W,X)
Q0=S.Matrix([[lam(X**j,r)for j in range(4)]for r in range(4)]).inv()
AA=[sum(q*X**j for j,q in enumerate(Q0*S.Matrix([f(IP(K*X**i),r)for r in range(4)])))for i in range(5)]
def vv(p):
    P=S.Poly(S.expand(p),X);return S.Matrix([P.nth(i) for i in range(4)])
def prim(p,*g):return S.Poly(S.expand(p),*g).clear_denoms()[1].primitive()[1].as_expr()
U=X*X-u*X+v
M=S.Matrix.hstack(*(vv(R(U*X**i))for i in range(4)))
Madj=M.adjugate()
def adj_num(h):
    p=S.Poly(S.expand(h),X)
    rhs=vv(sum(z*AA[e[0]]for e,z in p.terms()))
    return S.Poly(sum(z*X**i for i,z in enumerate(Madj*rhs)),X).as_expr()

Wm=W/66
def znum(p):
    return list(reversed(S.Poly(adj_num(p),X).all_coeffs()))
zz=[S.Poly(adj_num(p),X)for p in (U,X*U,S.Integer(1),X)]
V=[p.as_expr().subs(X,w)for p in zz]
Lc=[p.nth(3)for p in zz]
r0=prim(Lc[0]*V[1]-Lc[1]*V[0],w,u,v)
wrem=S.Poly(S.rem(Wm,U,X),X)
WA,WB=wrem.nth(0),wrem.nth(1)
Wt=Wm.subs(X,w)
MD= S.factor_list(r0)[1]
print('H7 quadratic factorization',[(S.total_degree(g),n,S.degree(g,w))for g,n in MD],flush=True)
MV=prim(M.det(),u,v)

# Only discard factors whose nonzero status was stated in the open chart.
assert all(S.total_degree(S.gcd(g,MV))==S.total_degree(g)for g,n in MD if S.degree(g,w)==0)
R=prim(S.prod(g for g,n in MD if S.degree(g,w)>0),w,u,v)
L0A=Lc[0]*V[2]-V[0]*Lc[2];L0B=Lc[0]*V[3]-V[0]*Lc[3]
D=prim(((WA*(w-u)-v*WB)*V[0]-WA*Lc[0]*Wt)*L0A+((WA+w*WB)*V[0]-WB*Lc[0]*Wt)*L0B,w,u,v)
F=S.factor_list(D)[1]
print('Bv reduced numerator factorization',[(S.total_degree(g),n,S.degree(g,w))for g,n in F],flush=True)
assert all(S.total_degree(S.gcd(g,MV))==S.total_degree(g)for g,n in F if S.degree(g,w)==0)
D=prim(S.prod(g for g,n in F if S.degree(g,w)>0),w,u,v)
DR=S.prem(D,R,w)
F=S.factor_list(DR)[1]
print('Bv quotient reduced factors',[(S.total_degree(g),n,S.degree(g,w))for g,n in F],flush=True)
LCtest=prim(S.Poly(R,w).LC(),u,v)
Content=prim(S.prod(g for g,n in F if S.degree(g,w)==0),u,v)
assert S.total_degree(Content)==4
DR=prim(S.prod(g for g,n in F if S.degree(g,w)>0),w,u,v)
H=S.resultant(R,DR,w)
print('symmetric H7+Bv projection',S.total_degree(H),[(S.total_degree(g),n,S.degree(g,u),S.degree(g,v))for g,n in S.factor_list(H)[1]],flush=True)

LC=prim(S.Poly(R,w).LC(),u,v)
print('lc degree',S.total_degree(LC),flush=True)
for g,n in S.factor_list(H)[1]:
    print('proj factor',S.total_degree(g),n,'gcd MV LC',S.total_degree(S.gcd(g,MV)),S.total_degree(S.gcd(g,LC)),flush=True)
for gg,n in MD:
    if S.degree(gg,w)==0: print('R discarded',S.total_degree(gg),n,S.total_degree(S.gcd(gg,MV)),flush=True)
print('DR lc degree',S.total_degree(S.Poly(DR,w).LC()),flush=True)

from flint import fmpq_mpoly_ctx, fmpq, fmpz_poly
C=fmpq_mpoly_ctx.get(('v','u'),'lex')
fv,fu=C.gens()
def tofl(p):
    return C.from_dict({(i,j):fmpq(int(q.p),int(q.q))for (i,j),q in S.Poly(p,v,u).terms()})
H0=next(g for g,n in S.factor_list(H)[1]if S.total_degree(g)==12)
Q=tofl(H0)
red=lambda p:p%Q
Wn=tofl(-S.Poly(DR,w).nth(0));Wd=tofl(S.Poly(DR,w).nth(1))
def hom(P,dim):
    p=S.Poly(P,w)
    return red(sum((red(tofl(p.nth(j))*red(Wn**j)*red(Wd**(dim-j)))for j in range(dim+1)),(fv-fv)))
A0=hom(V[0],3);Wx0=hom(Wt,4)
Rn=red(Wn*A0-tofl(Lc[0])*Wx0);Rd=red(Wd*A0)
pc=16*adj_num(X**2)-8*adj_num(X)+16*v*adj_num(S.Integer(1))
def lpoly(p):
    q=S.Poly(p,X)
    return red(Rd*(tofl(q.nth(2))+2*tofl(q.nth(3)))-Rn*tofl(q.nth(3)))
B0=lpoly(pc);B1=red((8-16*fu)*lpoly(adj_num(S.Integer(1))))
N=red(B0*B0+fu*B0*B1+fv*B1*B1)
print('using W and pole closed numerators; reduced degrees',N.degrees(),flush=True)

from math import factorial,lcm
from flint import fmpz
def integer_vcoeff(F):
    z=F.to_dict();dv,du=F.degrees()
    dd=1
    for x in z.values():dd=lcm(dd,int(x.denominator))
    pp=[fmpz_poly([int(z[(i,j)]*dd)if (i,j)in z else 0 for j in range(du+1)])for i in range(dv+1)]
    g=fmpz(0)
    for q in pp:
        for v0 in q.coeffs():g=g.gcd(v0)
    pp=[fmpz_poly([c//g for c in q.coeffs()])for q in pp]
    return pp
AA0=integer_vcoeff(Q);BB0=integer_vcoeff(N)
dQ1=max(i+j for i,Q in enumerate(AA0)for j,z in enumerate(Q.coeffs())if z)
dN1=max(i+j for i,Q in enumerate(BB0)for j,z in enumerate(Q.coeffs())if z)
assert dQ1==12 and dN1==112 and len(AA0)==13 and len(BB0)==12
sz=12*dN1
def at(z):
    A=fmpz_poly([q(z)for q in AA0]);B=fmpz_poly([q(z)for q in BB0])
    if not B:return fmpz(0)
    assert A.degree()==12
    return A.resultant(B)*A[12]**(11-B.degree())
values=[]
for k in range(sz+1):
    values.append(at(k-672))
    if k%192==0:print('exact interpolation samples',k,flush=True)
acc=fmpz_poly(0);ff=fmpz_poly([1]);den=fmpz(factorial(sz))
cur=values[:]
for i in range(sz+1):
    acc+=ff*(den*cur[0])
    if i==sz:break
    den//=i+1
    ff*=fmpz_poly([672-i,1])
    cur=[b-a for a,b in zip(cur,cur[1:])]
assert acc.degree()==1344
g=fmpz(0)
for co in acc.coeffs():g=g.gcd(co)
R0=fmpz_poly([co//g for co in acc.coeffs()])
assert at(-673)*acc(674)==at(674)*acc(-673)
assert acc(674)==at(674)*factorial(sz)
# The primitive exact polynomial is assembled before any factorization.
print('outer exact reconstructed degree',R0.degree(),flush=True)
_,sq=R0.factor_squarefree()
print('outer squarefree sequence',[(p.degree(),i)for p,i in sq],flush=True)
fac=[]
for sf,j in sq:
    _,sff=sf.factor()
    print('outer exact (degree,multiplicity) factors',[(q.degree(),i*j)for q,i in sff],flush=True)
    fac+=[(q,i*j)for q,i in sff]
print('outer low factors',[(str(P),n)for P,n in fac if P.degree()<=8],flush=True)

from flint import fmpq_poly
# Work in the projection's exact number fields only to classify degeneracies.
# The "bad" factors correspond to denominators explicitly excluded in the generic subchart.
Wrr=red(sum((red(tofl(S.Poly(Wm,X).nth(i))*red(Rn**i)*red(Rd**(4-i)))for i in range(5)),fv-fv))
Urr=red(Rn*Rn-fu*Rn*Rd+fv*Rd*Rd)
Bad=red(tofl(LC)*tofl(Content)*Wd*A0*Rd*Wx0*Wrr*Urr*tofl(MV))
def vcoef(F,pp):
    dic=F.to_dict();dv,du=F.degrees()
    return [fmpq_poly([dic.get((i,j),fmpq(0))for j in range(du+1)])%pp for i in range(dv+1)]
def cut(a):
    while a and a[-1]==0:a.pop()
    return a
class Field:
    def __init__(self,pp):
        self.pp=fmpq_poly(pp)
        self.one=fmpq_poly([1]);self.zero=fmpq_poly(0)
    def inv(self,x):
        if x==1:return self.one
        h,a,b=x.xgcd(self.pp)
        assert h==1
        return a%self.pp
    def divrem(self,A,B):
        a=cut(A[:]);n=len(B)-1
        if len(a)<=n:return [],a
        b=self.inv(B[-1])
        q=[self.zero for _ in range(len(a)-n)]
        while len(a)>n:
            k=len(a)-n-1
            r=(a[-1]*b)%self.pp;q[k]=r
            for i,z in enumerate(B):a[k+i]=(a[k+i]-r*z)%self.pp
            cut(a)
        return cut(q),a
    def gcd(self,A,B):
        A=cut(A[:]);B=cut(B[:])
        while B:
            if len(B)==1:return [self.one]
            A,B=B,self.divrem(A,B)[1]
        if not A:return []
        z=self.inv(A[-1]);return [(x*z)%self.pp for x in A]

from math import isqrt
from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
def fcoeff(q,fc):
    return fc(int(q.numerator))/fc(int(q.denominator))
def evu(U,uu,fc,pc):
    degv,degu=U.degrees()
    us=[uu**i for i in range(degu+1)]
    cr=[fc.zero()for _ in range(degv+1)]
    for (i,j),q in U.to_dict().items():cr[i]+=fcoeff(q,fc)*us[j]
    return pc(cr)

from flint import fmpz_mod_poly
def mprime(p):
    M=fmpz(2)**p-1
    x=fmpz(4)
    for _ in range(p-2):x=(x*x-2)%M
    assert x==0 and S.isprime(p)
    return int(M)
controls=[1279,2203,2281,3217,4253,4423,9689,9941,11213]
PRIMES=[mprime(j)for j in controls[:6]]
def modgcd(pp,prime):
    if int(pp.leading_coefficient())%prime==0:return None
    C=fmpz_mod_poly_ctx(prime)
    F=C([int(q)for q in pp.coeffs()]).monic()
    if F.gcd(F.derivative()).degree()!=0:return None
    def coef(F0):
        dv,du=F0.degrees()
        values=[[0]*(du+1)for j in range(dv+1)]
        for (i,j),q in F0.to_dict().items():
            values[i][j]=int(q.numerator)*pow(int(q.denominator),-1,prime)%prime
        return [C(row)%F for row in values]
    def r(a,b):
        z=b[-1].inverse_mod(F)
        a=a[:]
        while len(a)>=len(b):
            D=len(a)-len(b);q=(a[-1]*z)%F
            for j,x in enumerate(b):a[D+j]=(a[D+j]-q*x)%F
            cut(a)
        return a
    a,b=cut(coef(Q)),cut(coef(N))
    if len(a)!=13:return None
    try:
        while b:a,b=b,r(a,b)
        z=a[-1].inverse_mod(F)
    except (ValueError,ZeroDivisionError):return None
    a=[(q*z)%F for q in a]
    return [[int(f[j])for j in range(pp.degree())]for f in a]
def retr(c,m):
    z=isqrt(m//2)
    a,b,d,e=m,c,0,1
    while abs(b)>z:
        q=a//b;a,b,d,e=b,a-q*b,e,d-q*e
    if not e or abs(e)>z:return None
    if (b-c*e)%m:return None
    return fmpq(b,e)
def reconstruct_gcd(pp,F):
    q,v=vcoef(Q,F.pp),vcoef(N,F.pp)
    old=None;mod=1;used=0;n=17
    for p0 in PRIMES:
        mo=modgcd(pp,p0)
        if mo is None:continue
        if len(mo)>n:continue
        if len(mo)<n:n=len(mo);old=None;mod=1;used=0
        if old is None:
            old=[row[:]for row in mo];mod=p0
        else:
            inv=pow(mod%p0,-1,p0)
            old=[[a+(b-a)*inv%p0*mod for a,b in zip(x,y,strict=True)]for x,y in zip(old,mo,strict=True)]
            mod*=p0
        used+=1
        if len(mo)-1<1:raise RuntimeError('resultant factor cannot lose every common root')
        RR=[[retr(a,mod)for a in row]for row in old]
        if any(a is None for row in RR for a in row):continue
        G=[fmpq_poly(row)for row in RR]
        if G[-1]!=1:continue
        if F.divrem(q,G)[1] or F.divrem(v,G)[1]:continue
        print('reconstructed and exactly divided projection gcd',pp.degree(),len(G)-1,used,flush=True)
        return G
    print('unable to reconstruct',pp.degree(),n-1,used,flush=True)
    return None


# Switch pivots without changing the exact H,N projection.
L1A=Lc[1]*V[2]-V[1]*Lc[2];L1B=Lc[1]*V[3]-V[1]*Lc[3]
D1=prim(((WA*(w-u)-v*WB)*V[1]-WA*Lc[1]*Wt)*L1A+((WA+w*WB)*V[1]-WB*Lc[1]*Wt)*L1B,w,u,v)
F1=S.factor_list(D1)[1]
assert all(S.total_degree(S.gcd(g,MV))==S.total_degree(g)for g,n in F1 if S.degree(g,w)==0)
D1=prim(S.prod(g for g,n in F1 if S.degree(g,w)>0),w,u,v)
R1=S.prem(D1,R,w);F1=S.factor_list(R1)[1]
Content1=prim(S.prod(g for g,n in F1 if S.degree(g,w)==0),u,v)
R1=prim(S.prod(g for g,n in F1 if S.degree(g,w)>0),w,u,v)
H1=prim(S.resultant(R,R1,w),u,v)
assert sorted((S.total_degree(p),S.total_degree(S.gcd(p,LC)),S.total_degree(S.gcd(p,H0)),n)for p,n in S.factor_list(H1)[1])==[(4,4,0,4),(12,0,12,1)]
Wn1=tofl(-S.Poly(R1,w).nth(0));Wd1=tofl(S.Poly(R1,w).nth(1))
assert red(Wn1*Wd-Wn*Wd1)==0
def hom1(P,dim):
    p=S.Poly(P,w)
    return red(sum((red(tofl(p.nth(j))*red(Wn1**j)*red(Wd1**(dim-j)))for j in range(dim+1)),fv-fv))
A1=hom1(V[1],3);Wx1=hom1(Wt,4)
Rn1=red(Wn1*A1-tofl(Lc[1])*Wx1);Rd1=red(Wd1*A1)
assert red(Rn1*Rd-Rn*Rd1)==0
Wrh1=red(sum((red(tofl(S.Poly(Wm,X).nth(i))*red(Rn1**i)*red(Rd1**(4-i)))for i in range(5)),fv-fv))
Ur1=red(Rn1*Rn1-fu*Rn1*Rd1+fv*Rd1*Rd1)
Bad=red(Bad*tofl(Lc[0]))
Bad1=red(tofl(LC)*tofl(Content1)*tofl(Lc[1])*Wd1*A1*Rd1*Wx1*Wrh1*Ur1*tofl(MV))
good=[]
for pp,mm in fac:
    if pp.degree()==1 and pp[0]==-1 and pp[1]==2:
        print('separate actual half-sum factor',mm,flush=True);continue
    F=Field(pp)
    H=reconstruct_gcd(pp,F)
    assert H is not None
    bad,bad1=[vcoef(z,F.pp)for z in (Bad,Bad1)]
    G=H[:]
    while len(G)>1:
        g=F.gcd(F.gcd(G,bad),bad1)
        if len(g)<=1:break
        G,r=F.divrem(G,g)
        assert not r
    print('two pivot exact saturated field degrees',pp.degree(),mm,len(H)-1,len(G)-1,flush=True)
    if len(G)>1:good.append((pp,G))
assert [(P.degree(),len(G)-1)for P,G in good]==[(20,1),(38,1)]
print('two-pivot good field factors',[(P.degree(),len(G)-1)for P,G in good],flush=True)
from flint import nmod_mpoly_ctx,nmod_poly,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
def fcoeff(q,fc):
    return fc(int(q.numerator))/fc(int(q.denominator))
def pcoeff(q,fc):
    return fc(int(q.p))/fc(int(q.q))
def evu(U,uu,fc,pc):
    degv,degu=U.degrees()
    us=[uu**i for i in range(degu+1)]
    cr=[fc.zero()for _ in range(degv+1)]
    for (i,j),q in U.to_dict().items():cr[i]+=fcoeff(q,fc)*us[j]
    return pc(cr)
def gategeneric(su,pr,w0,rr,fc,pc):
    H=pc.gen()
    U=H**2-su*H+pr
    WW=pc([pcoeff(S.Poly(Wm,X).nth(i),fc)for i in range(5)])
    if WW(w0)==0 or WW(rr)==0 or U(rr)==0:return 'bad_gaussian'
    if U.gcd(WW).degree()!=0:return 'bad_U'
    def ah(h):
        return sum((h[j]*pc([pcoeff(S.Poly(AA[j],X).nth(i),fc)for i in range(4)])for j in range(h.degree()+1)),pc(0))
    V=U.inverse_mod(WW)
    Z0=((H-rr)*ah(U)*V)%WW;Z1=((H-rr)*ah(U*H)*V)%WW
    if Z0(w0)!=0 or Z1(w0)!=0:return 'bad_original'
    if rr==w0:return 'bad_sampled'
    T3=U*(H-w0)
    d3,rem=divmod(T3*WW(rr)-WW*T3(rr),H-rr)
    assert not rem
    Z3=((H-rr)*ah(d3)*V)%WW
    Q3,rem=divmod(Z3,H-w0)
    if rem:return 'initial_Bv'
    Qt,rem=divmod(Z1-w0*Z0,H-w0)
    assert not rem
    if Qt.degree()!=2:return 'lead_d'
    if Q3.gcd(Qt).degree()==0:return 'next_Bv'
    return 'COMMON'

def terminal_test(p):
    zc=fq_default_ctx(p,1);assert zc.zero()==0 and zc.one()!=0
    PP=fmpz_mod_poly_ctx(p)
    counts={}
    G0=16*adj_num(X**2)-8*adj_num(X)+16*v*adj_num(S.Integer(1))
    G1=(8-16*u)*adj_num(S.Integer(1))
    for F0,g in good:
        if len(g)!=2:return ('requires_v_extension',F0.degree(),len(g)-1)
        if int(F0.leading_coefficient())%p==0:return ('lead_u',F0.degree(),p)
        zz=PP([int(q)for q in F0.coeffs()])
        for ff,m in zz.factor()[1]:
            fc=fq_default_ctx(modulus=ff.monic(),fq_type='FQ_NMOD');pc=fq_default_poly_ctx(fc)
            u0=fc.gen()if ff.degree()>1 else fc(-int(ff.monic()[0]))
            try:v0=-sum((fcoeff(a,fc)*u0**j for j,a in enumerate(g[0].coeffs())),fc.zero())
            except ValueError:return ('rational_v_den',F0.degree(),p)
            ev=lambda z:evu(z,u0,fc,pc)(v0)
            D0,D1=ev(Bad),ev(Bad1)
            if D0==0 and D1==0:return ('bad_pivots',F0.degree(),p,ff.degree())
            s0=(Wn,Wd,Rn,Rd)if D0!=0 else(Wn1,Wd1,Rn1,Rd1)
            w0,rr=ev(s0[0])/ev(s0[1]),ev(s0[2])/ev(s0[3])
            def comp(k):
                z=S.Poly(k,X)
                a,b=[ev(tofl(z.nth(i)))for i in (2,3)]
                return a+(2-rr)*b
            cb0,cb1=comp(G0),comp(G1)
            if cb0*cb0+u0*cb0*cb1+v0*cb1*cb1!=0:key='companion'
            else:key=gategeneric(u0,v0,w0,rr,fc,pc)
            k=(F0.degree(),key)
            counts[k]=counts.get(k,0)+ff.degree()
            if key not in ('companion','next_Bv','initial_Bv','bad_original'):
                return ('remaining',F0.degree(),p,key)
    assert counts=={(20,'next_Bv'):20,(38,'companion'):38}
    print('explicit finite-field zero and nonzero controls passed',flush=True)
    print('two-pivot terminal exact check',p,sorted(counts.items()),flush=True)
    return True
assert terminal_test(97) is True
