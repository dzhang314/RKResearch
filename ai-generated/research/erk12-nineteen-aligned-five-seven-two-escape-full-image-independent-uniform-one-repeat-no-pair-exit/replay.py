import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-zero-pool-both-repeat-no-cross-exit"))
from gates import fm,m2u,linr,aslist,Df,prim_uni,verify_patterns

import flint,itertools,math
C=flint.fmpz_mpoly_ctx.get(['t','u','k','w','X']);t,u,k,w,X=C.gens();p=2*t;r=1-u;q=1-2*u;c=1-u*w
D=lambda x:132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
Dd=lambda x:660*x**4-1320*x**3+900*x*x-240*x+20
xs=[t,p,r,q];ys=[t**3,-4*t**3,k,-4*k]
Delta=math.prod(xs[i]-xs[j] for i in range(4)for j in range(i))
R=C.constant(0)
for i,z in enumerate(xs):
    den=math.prod(z-h for j,h in enumerate(xs)if i!=j)
    quo,rem=divmod(Delta,den);assert not rem
    R+=ys[i]*quo*math.prod(X-h for j,h in enumerate(xs)if i!=j)
def ev(R,x):
    d={}
    for (i,j,l,m,n),v in R.to_dict().items():
        q=C.from_dict({(i,j,l,m,0):int(v)})
        if n:q*=x**n
        d0=q.to_dict()
        for kk,a in d0.items():d[kk]=d.get(kk,0)+int(a)
    return C.from_dict(d)
R0=ev(R,0);Rd0=ev(R.derivative('X'),0);Rp=-4*t**3*Delta
Ef=t*Dd(p)*R0**2+Rp*((20*t-1)*R0+t*Rd0)
G=ev(R,c)-Delta*k*w*w*(2-w)
Rr=16*D(u*w)-w**3*(3*w*w-15*w+20)*D(2*u)
Rr,rem=divmod(Rr,w-2);assert not rem
H=2640*t**2*u**3*w-990*t**2*u**2*w-660*t**2*u**2+110*t**2*u*w+330*t**2*u-44*t**2-990*t*u**3*w+330*t*u**2*w+220*t*u**2-33*t*u*w-99*t*u+12*t+110*u**3*w-33*u**2*w-22*u**2+3*u*w+9*u-1
def pp(h,ctx=C):
    ds=h.to_dict();g=math.gcd(*(int(v)for v in ds.values()));out=ctx.from_dict({ki[:len(ctx.gens())]:int(v)//g for ki,v in ds.items()})
    return out if out.leading_coefficient()>0 else -out

assert Ef.degrees()==(17,10,2,0,0) and G.degrees()==(6,6,1,3,0)
assert Rr.degrees()==(0,5,0,4,0) and H.degrees()==(2,3,0,1,0)
# Independently check the actual paid I3 integral in rational polynomials.
CQ=flint.fmpq_mpoly_ctx.get(['t','u','k','w','X']);tq,uq,kq,wq,Y=CQ.gens()
pq=2*tq;rq=1-uq;qq=1-2*uq;cq=1-uq*wq
prod=(1-Y)*(Y-rq)*(Y-qq)*(Y-cq)*(Y**7/210-pq*Y**6/60+pq*pq*Y**5/60)
dat={}
for (i,j,h,m,n),v in prod.to_dict().items():
    kk=(i,j,h,m,0);dat[kk]=dat.get(kk,flint.fmpq(0))+v/(n+1)
den=math.lcm(*(int(v.q)for v in dat.values()))
ID=C.from_dict({ki:int(v.p)*(den//int(v.q))for ki,v in dat.items()})
assert pp(ID)==pp(H)
def strip(h,g,deg):
    q,r=divmod(h,g);assert not r and q.degrees()==deg
    return pp(q)
cross=(t+u-1)*(t+2*u-1)*(2*t+u-1)*(2*t+2*u-1)
Ef0=strip(Ef,t**7,(10,10,2,0,0))
G0=strip(G,t*u*(w-1),(5,5,1,2,0))
S=Ef0.resultant(G0,'k');assert S.degrees()==(18,18,0,4,0)
S0=strip(S,t*u**2*cross**2,(9,8,0,4,0))
TZ=flint.fmpz_mpoly_ctx.get(['t','u']);tt,uu=TZ.gens()
A=pp(Rr.resultant(H,'w'),TZ);B=pp(S0.resultant(H,'w'),TZ)
assert A.degrees()==(8,14) and B.degrees()==(17,16)
T=A.resultant(B,'u');assert T.degrees()==(366,0)
Q2=44*tt**2-12*tt+1;H8=14374800*tt**8-19819800*tt**7+12126400*tt**6-4286590*tt**5+956725*tt**4-138160*tt**3+12638*tt**2-672*tt+16
P0,rem=divmod(T,Q2**16*H8**16);assert not rem and P0.degrees()==(206,0)
assert 12**2-4*44==-32
print('uniform one-repeat no-pair gates: integer t resultant366 = no-real quadratic^16 * degree8^16 * degree206')

mod=flint.fmpq_poly([int(H8.to_dict().get((i,0),0))for i in range(9)])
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
def ev(P):
    ds=[{}for _ in range(P.degrees()[1]+1)]
    for (i,j),v in P.to_dict().items():ds[j][i]=int(v)
    return tr([flint.fmpq_poly([d.get(i,0)for i in range(max(d,default=0)+1)])%mod for d in ds])
g=gcd(ev(A),ev(B));rep=gcd(g,[i*g[i]for i in range(1,len(g))]);rad,rem=qr(g,rep);assert not rem;rad=norm(rad)
assert len(g)==5 and len(rad)==2
uv=-rad[0];tv=flint.fmpq_poly([0,1]);tp=[flint.fmpq_poly([1])];up=tp[:]
for _ in range(1,30):tp.append(tp[-1]*tv%mod);up.append(up[-1]*uv%mod)
def evw(P):
    out=[flint.fmpq_poly([0])for _ in range(P.degrees()[3]+1)]
    for (i,j,k,w,x),v in P.to_dict().items():
        assert k==x==0
        out[w]=(out[w]+int(v)*tp[i]*up[j])%mod
    return tr(out)
rr=evw(Rr);hh=evw(H);ss=evw(S0)
gw=gcd(rr,ss)
assert not hh and gw==[flint.fmpq_poly([1])]
print('degree8 I3-identically-zero exception: exact repeated-clock gcd1')



P206=prim_uni(flint.fmpz_poly([int(P0.to_dict().get((i,0),0))for i in range(207)]))
verify_patterns(P206,[(23,[2,2,4,5,6,10,19,39,56,63]),(29,[1,3,4,17,20,46,55,60]),(31,[7,9,20,24,31,115]),(37,[1,6,14,36,149]),(41,[2,6,88,110])])
pr,t0,u0,w0,k0=37,29,10,29,20
hp=fm(P206,pr);assert hp.degree()==206 and hp(t0)==0 and hp.derivative()(t0)!=0
ap=m2u(A,pr,1,{0:t0});bp=m2u(B,pr,1,{0:t0})
assert ap.degree()==14 and bp.degree()==16 and aslist(ap.gcd(bp))==[(-u0)%pr,1]
rr=m2u(Rr,pr,3,{0:t0,1:u0});hh=m2u(H,pr,3,{0:t0,1:u0});ss=m2u(S0,pr,3,{0:t0,1:u0})
assert rr.degree()==4 and aslist(rr.gcd(hh).gcd(ss))==[(-w0)%pr,1]
ef=m2u(Ef0,pr,2,{0:t0,1:u0});gf=m2u(G0,pr,2,{0:t0,1:u0,3:w0})
assert ef.degree()==2 and aslist(ef.gcd(gf))==[(-k0)%pr,1]
RF=m2u(R,pr,4,{0:t0,1:u0,2:k0})
assert aslist(RF)==[12,30,30,34]
x=flint.nmod_poly([0,1],pr);DD=Df(x);assert DD.degree()==5 and DD.gcd(DD.derivative()).degree()==0
p0=2*t0%pr;q0=(1-2*u0)%pr;c0=(1-u0*w0)%pr;assert c0==7
J3=(x-p0)*(x-q0)*(x-c0);K=(42*x*x*(1-x)**2*DD.derivative())%DD
cols=[(RF*J3*x**j)%DD for j in range(3)]+[K]
M=flint.nmod_mat([[int(c[i])for c in cols]for i in range(5)],pr)
assert M.tolist()==[[36,23,9,31],[22,20,28,15],[14,7,27,18],[36,33,8,8],[2,4,6,33]] and M.rank()==4
print('degree206 good place37 t29,u10,w29,k20; inactive three-host Cauchy matrix rank4')
print('uniform exactly-one repeat inlet with no complete middle pair excluded')
