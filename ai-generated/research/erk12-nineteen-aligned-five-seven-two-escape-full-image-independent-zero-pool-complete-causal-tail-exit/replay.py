import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-zero-pool-both-repeat-no-cross-exit"))

from gates import *
Ns,*_=build_gates()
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
N=[ZC.from_dict({(k[0],k[1],0):int(v)for k,v in h.to_dict().items()})for h in Ns]
LA=sum((n*Ln**i*Ld**(4-i)for i,n in enumerate(N)),ZC.constant(0))
assert LA.degrees()==(16,16,0) and len(LA.to_dict())==289
def prim(h,ctx):
    d={k[:len(ctx.gens())]:int(v)for k,v in h.to_dict().items()};g=math.gcd(*d.values());return ctx.from_dict({k:v//g for k,v in d.items()})
Tz=flint.fmpz_mpoly_ctx.get(['t','u']);tt,uu=Tz.gens();L=prim(LA,Tz)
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
R=L.resultant(HH,'u');assert R.degrees()==(656,0)
h8=5749920*tt**8-9060480*tt**7+6174520*tt**6-2370808*tt**5+560956*tt**4-84040*tt**3+7841*tt**2-420*tt+10
P0,rem=divmod(R,Df(2*tt)**8*h8**24);assert not rem and P0.degrees()==(424,0)
print('tail derivative resultant strips earned guards to (23,18); integer Cauchy resultant degree656')

# small degree8 exact field gcd
mod=flint.fmpq_poly([int(h8.to_dict().get((i,0),0))for i in range(9)])
def tr(a):
    while a and not a[-1]:a.pop()
    return a
def inv(a):
    g,q,_=a.xgcd(mod);assert g.degree()==0
    return (q/g[0])%mod
def norm(a):
    a=tr(a)
    if not a:return []
    iv=inv(a[-1]);return [(b*iv)%mod for b in a]
def qr(a,b):
    a=a[:];b=norm(b);quot=[flint.fmpq_poly([0])for _ in range(max(0,len(a)-len(b)+1))]
    while len(a)>=len(b) and a:
        c=a[-1];shift=len(a)-len(b);quot[shift]=c
        for k,q in enumerate(b):a[k+shift]=(a[k+shift]-c*q)%mod
        tr(a)
    return tr(quot),a
def gcd(a,b):
    a=norm(a);b=norm(b)
    while b:a,b=b,norm(qr(a,b)[1])
    return norm(a)
def ev(p):
    grouped=[{}for _ in range(p.degrees()[1]+1)]
    for (i,j),v in p.to_dict().items():grouped[j][i]=int(v)
    return tr([flint.fmpq_poly([d.get(i,0)for i in range(max(d,default=0)+1)])%mod for d in grouped])
rootg=gcd(ev(L),ev(HH));assert len(rootg)==5
rep=gcd(rootg,[i*rootg[i]for i in range(1,len(rootg))]);rad,rr=qr(rootg,rep);assert not rr;rad=norm(rad)
assert len(rad)==2 and gcd(rad,ev(prim(Ld,Tz)))==rad
print('degree8 multiplicity24: exact u gcd degree4, radical linear divides positive lambda denominator')


h=prim_uni(flint.fmpz_poly([int(P0.to_dict().get((i,0),0))for i in range(425)]))
verify_patterns(h,[(13,[2,2,4,6,13,86,128,183]),(17,[1,1,7,8,39,78,107,183]),(19,[1,10,121,292]),(23,[2,11,29,32,150,200])])
pr,t0,u0=43,16,2
ht=fm(h,pr);assert ht.degree()==424 and ht(t0)==0 and ht.derivative()(t0)!=0
lc=m2u(L,pr,1,{0:t0});hc=m2u(HH,pr,1,{0:t0})
assert lc.degree()==16 and hc.degree()==18 and aslist(lc.gcd(hc))==[(-u0)%pr,1]
nn=flint.nmod_poly([evalN(q,t0,u0,pr)for q in Ns],pr);assert nn.degree()==4
N0=nn*pow(int(nn[4]),-1,pr)
assert aslist(N0)==[14,7,39,18,1] and N0.gcd(N0.derivative()).degree()==0
ld=evalN(Ld,t0,u0,pr);ln=evalN(Ln,t0,u0,pr);assert ld
lam=ln*pow(ld,-1,pr)%pr;assert lam==9
X=flint.nmod_poly([0,1],pr);C0,rem=divmod(N0,X-lam);assert not rem and aslist(C0)==[8,24,27,1]
roots=[2,22,35]
assert C0==(X-roots[0])*(X-roots[1])*(X-roots[2])
def kval(t,a,b,p):
    S=(a+b)%p;P=a*b%p
    return (t*(660*(2*t)**4-1320*(2*t)**3+900*(2*t)**2-240*(2*t)+20)*P*P-(4*t*t-2*t*S+P)*((20*t-2)*P-t*S))%p
cross=[kval(t0,1-u0,z,pr)for z in roots]
pairs=[kval(t0,z,w,pr)for z,w in itertools.combinations(roots,2)]
assert cross==[21,10,37] and pairs==[2,20,25]
print('degree424 good place43 t16,u2, lambda9; cubic roots2,22,35, all forward marker tests nonzero')
print('all distinct-half both-fresh exactly-two overlaps excluded; complete independent nonuniform zero-pool exit')
