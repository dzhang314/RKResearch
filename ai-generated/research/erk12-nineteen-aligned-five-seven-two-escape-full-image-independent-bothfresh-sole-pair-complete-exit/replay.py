import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-zero-pool-both-repeat-no-cross-exit"))
from gates import *
C=flint.fmpq_mpoly_ctx.get(['t','u','X']);t,u,X=C.gens();p=2*t;q=1-2*u
f=X**2*(X-p)**2;g=(1-X)**2*(X-q)**2
def intX(h,k):
    d={}
    for (i,j,l),v in h.to_dict().items():
        if k==0:d[(i,j,0)]=d.get((i,j,0),flint.fmpq(0))+v/(l+1)
        else:d[(i,j,l+k)]=v/math.prod(range(l+1,l+k+1))
    return C.from_dict(d)
Lden=intX(g*intX(f,2),0);Lnum=intX(g*intX(X*f,2),0)
ZC=flint.fmpz_mpoly_ctx.get(['t','u','a']);tz,uz,a=ZC.gens()
def ints(ps,ctx=ZC):
    den=math.lcm(*(int(v.q)for h in ps for v in h.to_dict().values()))
    ds=[{k[:len(ctx.gens())]:int(v.p)*(den//int(v.q))for k,v in h.to_dict().items()}for h in ps]
    h=math.gcd(*(v for d in ds for v in d.values()))
    return [ctx.from_dict({k:v//h for k,v in d.items()})for d in ds]
Ld,Ln=ints([Lden,Lnum])
assert Ln==3960*tz**2*uz**2-1320*tz**2*uz+132*tz**2-1760*tz*uz**2+528*tz*uz-48*tz+220*uz**2-60*uz+5
assert Ld==10560*tz**2*uz**2-3960*tz**2*uz+440*tz**2-3960*tz*uz**2+1320*tz*uz-132*tz+440*uz**2-132*uz+12
print('paid lambda numerator/denominator exact bidegree(2,2)')
def prim(h,ctx):
    d={k[:len(ctx.gens())]:int(v)for k,v in h.to_dict().items()};g=math.gcd(*d.values());return ctx.from_dict({k:v//g for k,v in d.items()})
Tz=flint.fmpz_mpoly_ctx.get(['t','u']);tt,uu=Tz.gens()
Dder=lambda x:660*x**4-1320*x**3+900*x*x-240*x+20
# Null forward model pi from reflected fresh functional ell_r.
r=a
Bi=[[1680,-30240,151200,-277200,166320],[-30240,529200,-2570400,4573800,-2661120],[151200,-2570400,12146400,-21067200,11975040],[-277200,4573800,-21067200,35758800,-19958400],[166320,-2661120,11975040,-19958400,10977120]]
ell=[1-r]+[j*(2*uz)**(j-1)for j in range(2,6)]
pi=[sum((Bi[j][i]*ell[i]for i in range(5)),ZC.constant(0))for j in range(5)]
p=2*tz;pp=sum((pi[j]*p**(j+1)for j in range(5)),ZC.constant(0));pd=sum(((j+1)*pi[j]*p**j for j in range(5)),ZC.constant(0));p1=pi[0]
Dlambda=132*Ln**5-330*Ln**4*Ld+300*Ln**3*Ld**2-120*Ln**2*Ld**3+20*Ln*Ld**4-Ld**5
Pilambda=sum((pi[j]*Ln**(j+1)*Ld**(4-j)for j in range(5)),ZC.constant(0))
C1=Df(p)*Pilambda-pp*Dlambda
# exact remove lambda-p factor (nonzero); maybe D(p) further factor
C1,rem=divmod(C1,Ln-p*Ld);assert not rem
# rank3 + tail L' root x=lambda implies polynomial quadratic lacking rho_f
C2=((Ln-p*Ld)*pp-Ln*p*Df(p)*p1)*pd+Ln*p*pp*Dder(p)*p1

assert C1.degrees()==(12,12,1) and C2.degrees()==(12,10,2)
H=C1.resultant(C2,'a');assert H.degrees()==(36,26,0)
guard=tz*uz**2*Df(p)*Ln**2*(p*Ld-Ln)
H0,rem=divmod(H,guard);assert not rem and H0.degrees()==(23,18,0)
HH=prim(H0,Tz);assert HH.degrees()==(23,18)



# All columns in the next minor are fixed rational moments, scaled by 12!.
def det5(rows):
    return sum((-1)**sum(f[i]>f[j] for i in range(5) for j in range(i+1,5))
               *math.prod(rows[i][j] for i,j in enumerate(f))
               for f in itertools.permutations(range(5)))

def scaled_moments():
    d=math.factorial(12)
    ans=[]
    for i in range(1,6):
        row=[]
        for j in range(7):
            v,r=divmod(d*math.factorial(i)*math.factorial(j),math.factorial(i+j+1))
            assert r==0
            row.append(v)
        ans.append(row)
    return ans

MOM=scaled_moments()
def col(co,off=0):
    return [sum(c*MOM[i][j+off] for j,c in enumerate(co) if c) for i in range(5)]

def pencil_f(co):
    return [Ld*y-Ln*z for y,z in zip(col(co,1),col(co))]

fco=[0,0,p*p,-2*p,1]
jf=[0]+[fco[j]*(60//(j+1)) for j in range(5)]
j2f=[0,0]+[fco[j]*(60//((j+1)*(j+2))) for j in range(5)]
assert all(not fco[j] or 60%((j+1)*(j+2))==0 for j in range(5))
F=[fco,[0]+fco,jf]
C3raw=det5(list(zip(*(list(map(pencil_f,F))+[col(j2f),ell]))))
C3tmp,r0=divmod(C3raw,tz**2);assert not r0
C3=prim(C3tmp,ZC);assert C3.degrees()==(11,10,1)
c13,r0=divmod(C1.resultant(C3,'a'),uz);assert not r0
c23,r0=divmod(C2.resultant(C3,'a'),uz**2*tz**3);assert not r0
S13,S23=prim(c13,Tz),prim(c23,Tz)
assert S13.degrees()==(23,17) and S23.degrees()==(30,20)
print('supported output gate C3: degree (11,10,1); two primitive projections (23,17) and (30,20)')

RR=S13.resultant(HH,'u');assert RR.degrees()==(796,0)
rd=RR.to_dict()
R796=prim_uni(flint.fmpz_poly([int(rd.get((j,0),0)) for j in range(797)]))
z=flint.fmpz_poly([0,1])
Guard=z**18*Df(2*z)**8
other,rr=divmod(R796,Guard)
assert not rr
assert other.degree()==738
_, factors=other.factor()
assert sorted((int(P.degree()),int(e)) for P,e in factors)==[(8,42),(12,2),(60,2),(258,1)]
assert math.prod(P**e for P,e in factors)==other
assert Guard*other==R796
data={int(P.degree()):P for P,e in factors}
print('degree796 projection verified: t^18 D(2t)^8 P8^42 P12^2 P60^2 P258')

P8,P12,P60,P258=map(data.__getitem__,[8,12,60,258])
verify_patterns(P8,[(13,[1,3,4]),(17,[1,1,6]),(19,[8])])
verify_patterns(P12,[(13,[1,3,8]),(17,[12])])
verify_patterns(P60,[(13,[1,2,4,10,19,24]),(17,[3,57]),(41,[2,12,17,29])])
verify_patterns(P258,[(23,[1,1,4,10,34,61,147]),(29,[1,2,2,23,32,198]),(31,[1,4,10,24,98,121]),(37,[1,3,20,21,25,188]),(47,[1,1,24,58,174]),(53,[2,5,7,39,205])])

def good_root(P,pr,t0):
    Pp=fm(P,pr)
    assert Pp.degree()==P.degree() and Pp(t0)==0 and Pp.derivative()(t0)!=0

def residue_u(pr,t0):
    r=[m2u(F,pr,1,{0:t0}) for F in [HH,S13,S23]]
    assert r[0].degree()==18
    return r[0].gcd(r[1]).gcd(r[2])

def bivar(A):
    assert A.degrees()[2]==0
    return Tz.from_dict({k[:2]:v for k,v in A.to_dict().items()})

def exact_fiber(P,pr,t0,u0,expected,seed1,seed2):
    mod=flint.fmpq_poly(P)
    def tr(a):
        while a and not a[-1]:a.pop()
        return a
    def inv(a):
        g,q,_=a.xgcd(mod);assert g.degree()==0
        return (q/g[0])%mod
    def norm(a):
        a=tr(a)
        if not a:return []
        iv=inv(a[-1])
        return [(b*iv)%mod for b in a]
    def qr(a,b):
        a=a[:];b=norm(b);Qu=[flint.fmpq_poly([0]) for _ in range(max(0,len(a)-len(b)+1))]
        while len(a)>=len(b) and a:
            s=len(a)-len(b);v=a[-1];Qu[s]=v
            for j,z in enumerate(b):a[s+j]=(a[s+j]-v*z)%mod
            tr(a)
        return tr(Qu),a
    def gcd(a,b):
        a,b=norm(a),norm(b)
        while b:a,b=b,norm(qr(a,b)[1])
        return a
    def ev(V):
        coeffs=[{} for _ in range(int(V.degrees()[1])+1)]
        for (i,j),x in V.to_dict().items():coeffs[int(j)][int(i)]=int(x)
        return tr([flint.fmpq_poly([g.get(i,0) for i in range(max(g,default=0)+1)])%mod for g in coeffs])

    g=gcd(ev(seed1),ev(seed2))
    if P.degree()==12:
        assert len(g)==3 and not g[0]
        g=g[1:]
    assert len(g)==2 and g[-1]==1
    ur=-g[0]
    good_root(P,pr,t0)
    assert int(fm(ur.numer(),pr)(t0))*pow(int(ur.denom()),-1,pr)%pr==u0
    xu=flint.nmod_poly([0,1],pr)
    assert residue_u(pr,t0)==(xu-u0)**expected
    for V in (HH,S13,S23):
        Q=ev(V)
        for i0 in range(expected):
            Q,rem=qr(Q,g)
            assert not rem
    if P.degree()==8:
        assert not qr(ev(bivar(Ld)),g)[1]
        print('P8: exact common linear root to power6, residue upper bound6, l=0')
    else:
        def evroot(V):
            vals=[]
            for j in range(int(V.degrees()[2])+1):
                Vj=Tz.from_dict({k[:2]:v for k,v in V.to_dict().items() if k[2]==j})
                rem=qr(ev(Vj),g)[1]
                vals.append(rem[0] if rem else flint.fmpq_poly([0]))
            return vals
        c=evroot(C1);assert len(c)==2 and c[1]
        rb=-c[0]*inv(c[1])%mod
        for V in (C1,C2,C3,p1,pp,pd):
            s=flint.fmpq_poly([0])
            for a0 in evroot(V)[::-1]:s=(s*rb+a0)%mod
            assert not s
        print('P12: exact unique half-scale fiber, C1 affine leader nonzero, pi(p)=0')

exact_fiber(P8,17,11,10,6,bivar(Ld),bivar(Ln))
exact_fiber(P12,19,9,9,1,bivar(p1.resultant(pd,'a')),bivar(p1.resultant(pp,'a')))
good_root(P60,23,0)
assert residue_u(23,0).degree()==0
print('P60: p23 t=0 reduction, integral u forced by full degree; triple gcd1')

pr,t0,u0,rb=13,8,6,1
good_root(P258,pr,t0)
assert aslist(residue_u(pr,t0))==[7,1]
Ss=[m2u(F,pr,2,{0:t0,1:u0}) for F in [C1,C2,C3]]
assert Ss[0].degree()==1 and aslist(Ss[0].gcd(Ss[1]).gcd(Ss[2]))==[12,1]
ln,l=[int(m2u(F,pr,2,{0:t0,1:u0})(rb)) for F in (Ln,Ld)]
lam=ln*pow(l,-1,pr)%pr;assert lam==5
x0=2*t0%pr; d0=Df(x0)%pr
q0,q1,q2=[int(m2u(F,pr,2,{0:t0,1:u0})(rb)) for F in (pp,pd,p1)]
assert d0 and q0 and (x0-lam)%pr
rf=lam*x0*(q0*Dder(x0)-q1*d0)*pow(q0*(x0-lam)%pr,-1,pr)%pr
assert rf==0 and (q1-rf*q2)%pr==0
f0=[0,0,x0*x0,-2*x0,1]
jf0=[0]+[f0[j]*pow(j+1,-1,pr)%pr for j in range(5)]
Hrs=[1-rb]+[j*pow(2*u0,j-1,pr) for j in range(2,6)]
W=[f0,[0]+f0,jf0,[0,2*x0,rf-1]]
v=[[(y-lam*x)%pr for x,y in zip(col(F),col(F,1))] for F in W]+[Hrs]
mat=list(zip(*v))
value=int(flint.nmod_mat(mat,pr).det())
assert value!=0 and value*pow(math.factorial(12),-4,pr)%pr==2
print('P258: p13 residues t,u,rb,lambda,rf=8,6,1,5,0; pencil minor unscaled=2')
print('one complete middle pair with two fresh inlets impossible in the scoped chart')
