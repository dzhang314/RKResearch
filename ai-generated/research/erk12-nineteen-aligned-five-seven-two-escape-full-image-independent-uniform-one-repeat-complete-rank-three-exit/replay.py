import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-zero-pool-both-repeat-no-cross-exit"))
from gates import fm,m2u,aslist,Df,prim_uni,verify_patterns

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

def strip(h,d):
    q,r=divmod(h,d);assert not r
    return pp(q)
Ef0=strip(Ef,t**7);G0=strip(G,t*u*(w-1));cross=(t+u-1)*(t+2*u-1)*(2*t+u-1)*(2*t+2*u-1)
S0=strip(Ef0.resultant(G0,'k'),t*u*u*cross**2)
Bi=[[1680,-30240,151200,-277200,166320],[-30240,529200,-2570400,4573800,-2661120],[151200,-2570400,12146400,-21067200,11975040],[-277200,4573800,-21067200,35758800,-19958400],[166320,-2661120,11975040,-19958400,10977120]]
ell=[]
for i in range(1,6):
    quot,rem=divmod(u**i*(16*w**i-2**i*w**3*(3*w*w-15*w+20)),u*w*(w-2))
    assert not rem;ell.append(quot)
pi=sum((sum((Bi[j][i]*ell[i]for i in range(5)),C.constant(0))*X**(j+1)for j in range(5)),C.constant(0))
pi=pp(pi)
Q=R0*ev(pi.derivative('X'),p)+Rp*ev(pi.derivative('X'),0)

Q0=strip(Q,t**3)
Qt=G0.resultant(Q0,'k');Qe=Ef0.resultant(Q0,'k')

BJ=flint.fmpq_mat([[flint.fmpq(math.factorial(i)*math.factorial(j),math.factorial(i+j+2))for j in range(1,6)]for i in range(1,6)])
assert BJ*flint.fmpq_mat(Bi)==flint.fmpq_mat([[int(i==j)for j in range(5)]for i in range(5)])
assert Q0.degrees()==(7,9,1,3,0)
assert Qt.degrees()==(11,13,0,5,0) and Qe.degrees()==(20,24,0,6,0)
B0=strip(Qt,t*u*cross);assert B0.degrees()==(6,8,0,5,0)
H23=12*t*t*u-10*t*t+24*t*u*u-36*t*u+15*t+12*u**3-24*u*u+18*u-5
QF=strip(Qe,t*u*u*cross**2*H23);assert QF.degrees()==(9,11,0,6,0)
TZ=flint.fmpz_mpoly_ctx.get(['t','u']);tt,uu=TZ.gens()
H23=pp(H23,TZ);VV=pp(Rr.resultant(S0,'w'),TZ);assert VV.degrees()==(36,40)
T=H23.resultant(VV,'u');assert T.degrees()==(160,0)
unit,fac=T.factor();g0=TZ.constant(unit);POLS={}
for f,e in fac:
    assert e==1;g0*=f
    d=f.degrees()[0];POLS[d]=prim_uni(flint.fmpz_poly([int(f.to_dict().get((i,0),0))for i in range(d+1)]))
assert g0==T and sorted(POLS)==[38,122]
print('small rank-three family: exact resultant160, factors38 and122')
PAT={38:[(13,[7,31]),(23,[3,8,11,16])],122:[(13,[1,3,5,7,106]),(19,[1,1,2,6,16,23,73]),(23,[2,15,16,22,22,45]),(37,[1,2,3,19,39,58])]}
for d in [38,122]:
    print('degree',d,'irreducibility')
    verify_patterns(POLS[d],PAT[d])
def rank4(pr,t0,u0,w0,RF,expected):
    x=flint.nmod_poly([0,1],pr);DD=Df(x);assert DD.degree()==5
    J3=(x-2*t0)*(x-(1-2*u0))*(x-(1-u0*w0));K=(42*x*x*(1-x)**2*DD.derivative())%DD
    cols=[RF*J3*x**j%DD for j in range(3)]+[K]
    M=flint.nmod_mat([[int(c[i])for c in cols]for i in range(5)],pr)
    assert M.tolist()==expected and M.rank()==4
for d,pr,t0,u0,w0 in [(38,41,8,25,38),(122,31,23,3,21)]:
    fp=fm(POLS[d],pr);assert fp.degree()==d and fp(t0)==0 and fp.derivative()(t0)!=0
    h0=m2u(H23,pr,1,{0:t0});v0=m2u(VV,pr,1,{0:t0})
    assert h0.degree()==3 and v0.degree()==40 and aslist(h0.gcd(v0))==[(-u0)%pr,1]
    rr=m2u(Rr,pr,3,{0:t0,1:u0});ss=m2u(S0,pr,3,{0:t0,1:u0});bb=m2u(B0,pr,3,{0:t0,1:u0})
    assert rr.degree()==4
    g=rr.gcd(ss).gcd(bb)
    if d==122:
        assert g.degree()==0
        print('degree122: forced t23,u3 mod31; no integral w')
        continue
    assert aslist(g)==[(-w0)%pr,1]
    ef=m2u(Ef0,pr,2,{0:t0,1:u0});gf=m2u(G0,pr,2,{0:t0,1:u0,3:w0});qq=m2u(Q0,pr,2,{0:t0,1:u0,3:w0})
    assert (ef.degree(),gf.degree(),qq.degree())==(1,0,0) and ef.gcd(gf).gcd(qq).degree()==0
    RF=m2u(R.derivative('k'),pr,4,{0:t0,1:u0,2:0});assert aslist(RF)==[0,10,34,2]
    rank4(pr,t0,u0,w0,RF,[[13,38,28,40],[37,32,11,4],[1,5,30,28],[12,40,10,18],[14,6,14,32]])
    print('degree38: forced t8,u25,w38 mod41; k infinity rank4')

# Large family: eliminate t first, then the repeat variable w. This avoids a giant u-resultant.
UZ=flint.fmpz_mpoly_ctx.get(['u','w']);uu,ww=UZ.gens()
def up(h):
    d=h.to_dict();g=math.gcd(*(int(v)for v in d.values()));out=UZ.from_dict({(kk[1],kk[3]):int(v)//g for kk,v in d.items()})
    return out if out.leading_coefficient()>0 else -out
RR=up(Rr)
F1=up(S0.resultant(B0,'t'));F2=up(S0.resultant(QF,'t'))
assert F1.degrees()==(100,69) and F2.degrees()==(165,90)
T1=F1.resultant(RR,'w');T2=F2.resultant(RR,'w')
assert T1.degrees()==(552,0) and T2.degrees()==(804,0)
def uni(h):return prim_uni(flint.fmpz_poly([int(h.to_dict().get((i,0),0))for i in range(h.degrees()[0]+1)]))
P=prim_uni(uni(T1).gcd(uni(T2)));assert P.degree()==360
print('large rank-three family: integer u-resultants552,804; exact gcd degree360')
verify_patterns(P,[(23,[2,3,5,42,308]),(31,[1,2,10,35,61,251]),(37,[5,10,49,53,69,174]),(41,[1,1,4,13,13,328])])
pr=17;u0=6;w0=3;t0=5;k0=10
fp=fm(P,pr);assert fp.degree()==360 and fp(u0)==0 and fp.derivative()(u0)!=0
rf=m2u(RR,pr,1,{0:u0});ff=m2u(F1,pr,1,{0:u0});fg=m2u(F2,pr,1,{0:u0})
assert rf.degree()==4 and aslist(rf.gcd(ff).gcd(fg))==[(-w0)%pr,1]
ss=m2u(S0,pr,0,{1:u0,3:w0});bb=m2u(B0,pr,0,{1:u0,3:w0});qq=m2u(QF,pr,0,{1:u0,3:w0})
assert ss.degree()==9 and bb.degree()==6 and aslist(ss.gcd(bb).gcd(qq))==[(-t0)%pr,1]
ef=m2u(Ef0,pr,2,{0:t0,1:u0});gf=m2u(G0,pr,2,{0:t0,1:u0,3:w0});qq=m2u(Q0,pr,2,{0:t0,1:u0,3:w0})
assert ef.degree()==2 and aslist(ef.gcd(gf).gcd(qq))==[(-k0)%pr,1]
RF=m2u(R,pr,4,{0:t0,1:u0,2:k0});assert aslist(RF)==[15,3,10,7]
rank4(pr,t0,u0,w0,RF,[[2,12,10,14],[4,0,16,1],[11,16,10,2],[12,15,8,11],[3,11,0,3]])
print('degree360: forced u6,w3,t5,k10 mod17; inactive Cauchy rank4')
print('entire uniform exactly-one-repeat rank-three chart excluded')
