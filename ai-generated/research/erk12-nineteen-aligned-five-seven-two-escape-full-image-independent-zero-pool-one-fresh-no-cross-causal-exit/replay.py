import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-zero-pool-both-repeat-no-cross-exit"))

from gates import *
Ns,Rf,Rr,Af,Ar=build_gates()
C=flint.fmpq_mpoly_ctx.get(['t','u','w','X']);t,u,w,X=C.gens();p=2*t;r=1-u;q=1-2*u;a=1-u*w
J3=X**7/210-p*X**6/60+p*p*X**5/60
prod=(1-X)*(X-r)*(X-q)*(X-a)*J3

data={}
for (i,j,k,l),v in prod.to_dict().items():data[(i,j,k,0)]=data.get((i,j,k,0),flint.fmpq(0))+v/(l+1)
I=C.from_dict(data)
ZC=flint.fmpz_mpoly_ctx.get(['t','u','w']);tz,uz,wz=ZC.gens()
def prim(f,ctx=ZC):
    d=f.to_dict();den=math.lcm(*(int(c.q)for c in d.values())) if isinstance(next(iter(d.values())),flint.fmpq) else 1
    ints={k[:len(ctx.gens())]:int(c.p)*(den//int(c.q)) if isinstance(c,flint.fmpq) else int(c) for k,c in d.items()}
    g=math.gcd(*ints.values());return ctx.from_dict({k:v//g for k,v in ints.items()})
H=prim(I);R=ZC.from_dict({(k[0],k[1],k[3]):int(v)for k,v in Rr.to_dict().items()})
N=[ZC.from_dict({(k[0],k[1],0):int(v)for k,v in h.to_dict().items()})for h in Ns]
Nw=sum((n*(1-uz*wz)**i for i,n in enumerate(N)),ZC.constant(0))
assert H.degrees()==(2,3,1)
G=R.resultant(H,'w');F=Nw.resultant(H,'w')
TZ=flint.fmpz_mpoly_ctx.get(['t','u']);tt,uu=TZ.gens()
G,F=prim(G,TZ),prim(F,TZ)
assert G.degrees()==(8,14) and F.degrees()==(16,20)
# remove only u factor nonzero
def strip(h):
    out=h
    while True:
        q,r=divmod(out,uu)
        if r:return out
        out=q
G=strip(G);F=strip(F)
assert G.degrees()==(8,14) and F.degrees()==(16,16)
print('I3 linear repeat-clock gate degree(2,3,1); resultant gates(8,14),(16,16)')
T=G.resultant(F,'u')

unit,fac=T.factor();prod=TZ.constant(unit)
for h,e in fac:prod*=h**e
assert prod==T and T.degrees()==(352,0)
assert sorted((h.degrees()[0],e)for h,e in fac)==[(8,1),(8,1),(8,1),(8,16),(16,1),(184,1)]
print('integer t resultant degree352, factor degrees8,8,8,16,184 simple and degree8 mult16')
# Use exact quotient algebra for small strata.
def nf_gcd(mod,ps):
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
    rr=ev(ps[0])
    for p in ps[1:]:rr=gcd(rr,ev(p))
    return rr,(norm,qr,gcd,ev,tr)
early=tt*uu*(tt-uu)*(tt+uu-1)*(2*tt+2*uu-1)*(tt+2*uu-1)*(2*tt+uu-1)*Df(tt)*Df(2*tt)*Df(uu)*Df(2*uu)
leader=TZ.from_dict({k[:2]:int(v)for k,v in Ns[4].to_dict().items()})

def uni(h):
    return flint.fmpz_poly([int(h.to_dict().get((i,0),0))for i in range(h.degrees()[0]+1)])
count=0
for hp,e in fac:
    h=uni(hp)
    if e!=1 or h.degree()==184:continue
    g,ops=nf_gcd(flint.fmpq_poly(h),[G,F]);norm,qr,gcd,ev,tr=ops
    assert len(g)==2
    gd=[i*g[i]for i in range(1,len(g))];rep=gcd(g,gd);rad,rem=qr(g,rep);assert not rem;rad=norm(rad)
    assert len(rad)==2 and gcd(rad,ev(early))==rad
    count+=1
assert count==4
print('four simple small factors: exact u gcd linear divides nonzero early guard')

# Repeated degree-eight exceptional stratum: I3 identically zero only here.
hp,e=next((h,e)for h,e in fac if e==16)
h=uni(hp);mod=flint.fmpq_poly(h)
g,ops=nf_gcd(mod,[G,F]);norm,qr,gcd,ev,tr=ops
assert len(g)==5
gd=[i*g[i]for i in range(1,len(g))];rep=gcd(g,gd);rad,rem=qr(g,rep);assert not rem;rad=norm(rad);assert len(rad)==2
uval=-rad[0]
tval=flint.fmpq_poly([0,1]);up=[flint.fmpq_poly([1])];tp=up[:]
for k in range(1,30):up.append(up[-1]*uval%mod);tp.append(tp[-1]*tval%mod)
def evalw(P):
    out=[flint.fmpq_poly([0])for _ in range(P.degrees()[2]+1)]
    for (i,j,k),c in P.to_dict().items():out[k]=(out[k]+int(c)*tp[i]*up[j])%mod
    return tr(out)
rw=evalw(R);hw=evalw(H);nw=evalw(Nw)
assert len(rw)==5 and not hw and len(nw)==5
assert gcd(rw,nw)==[flint.fmpq_poly([1])]
print('multiplicity16 degree8 exception: u radical linear, I3 identically zero, exact repeat/Cauchy w gcd1')

# Irreducible degree184 remaining field, using full degree squarefree Rabin partitions.
h=uni(next(h for h,e in fac if h.degrees()[0]==184))
verify_patterns(h,[(13,[2,4,4,5,6,163]),(17,[1,1,1,1,2,3,4,171]),(19,[3,4,5,6,6,13,31,50,66]),(23,[1,2,8,38,43,92]),(29,[5,14,36,50,79])])
pr,t0,u0,w0=31,4,26,10
ht=fm(h,pr);assert ht.degree()==h.degree() and ht(t0)==0 and ht.derivative()(t0)!=0
g=m2u(G,pr,1,{0:t0});f=m2u(F,pr,1,{0:t0})
assert g.degree()==14 and f.degree()==16 and aslist(g.gcd(f))==[(-u0)%pr,1]
nn=flint.nmod_poly([evalN(q,t0,u0,pr)for q in Ns],pr);assert nn.degree()==4
N0=nn*pow(int(nn[4]),-1,pr)
assert aslist(N0)==[14,4,19,8,1] and N0.gcd(N0.derivative()).degree()==0
rr=m2u(R,pr,2,{1:u0});hh=m2u(H,pr,2,{0:t0,1:u0});nw=m2u(Nw,pr,2,{0:t0,1:u0})
assert nw.degree()==4 and aslist(rr.gcd(hh).gcd(nw))==[(-w0)%pr,1]
c0=(1-u0*w0)%pr;assert c0==20
X=flint.nmod_poly([0,1],pr);C0,rem=divmod(N0,X-c0)
assert not rem and aslist(C0)==[21,21,28,1]
S=-int(C0[2])-X;P=int(C0[1])+X*(int(C0[2])+X)
d=int(Df(2*X).derivative()(t0))*pow(2,-1,pr)%pr
K=t0*d*P*P-(4*t0*t0-2*t0*S+P)*((20*t0-2)*P-t0*S)
assert aslist(K)==[16,5,24,11,2] and int(C0.resultant(K))==19
print('degree184 good place31 t4,u26,w10; residual cubic',aslist(C0),'fresh-pair norm resultant19')
print('one-fresh no-cross unequal-scale zero-pool chart excluded')
