import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-zero-pool-both-repeat-no-cross-exit"))
from gates import fm,m2u,linr,aslist,Df,prim_uni,verify_patterns

import flint,itertools,math
C=flint.fmpz_mpoly_ctx.get(['t','u','k','X']);t,u,k,X=C.gens();p=2*t;r=1-u;q=1-2*u
D=lambda x:132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
Dd=lambda x:660*x**4-1320*x**3+900*x*x-240*x+20
xs=[t,p,r,q];ys=[t**3,-4*t**3,k,-4*k]
Delta=math.prod(xs[i]-xs[j] for i in range(4)for j in range(i))
R=C.constant(0)
for i,v in enumerate(xs):
    den=math.prod(v-h for j,h in enumerate(xs) if i!=j)
    quo,rem=divmod(Delta,den);assert not rem
    R+=ys[i]*quo*math.prod(X-h for j,h in enumerate(xs)if i!=j)
def ev(R,X0):
    d={}
    for (i,j,h,n),v in R.to_dict().items():d[(i,j,h,0)]=d.get((i,j,h,0),0)+int(v)*X0**n
    return C.from_dict(d)
R0=ev(R,0);R1=ev(R,1);Rd0=ev(R.derivative('X'),0);Rd1=ev(R.derivative('X'),1)
Rp=-4*t**3*Delta;Rq=-4*k*Delta
Ef=t*Dd(p)*R0**2+Rp*((20*t-1)*R0+t*Rd0)
Er=u*Dd(q)*R1**2+Rq*((20*u-1)*R1-u*Rd1)

# Necessary determinant: R Q_3 + linear D span contains B=FG.
B=X*X*(p-X)*(1-X)**2*(X-q)
cols=[R*X**j for j in range(4)]+[D(X),X*D(X),B]
def cx(P,j):return C.from_dict({(i,h,k,0):int(v)for (i,h,k,l),v in P.to_dict().items()if l==j})
M=[[cx(c,i)for c in cols]for i in range(7)]
def det(A):
    n=len(A);v=C.constant(0)
    for p in itertools.permutations(range(n)):
        s=C.constant((-1)**sum(p[i]>p[j]for i in range(n)for j in range(i+1,n)))
        for i,j in enumerate(p):s*=A[i][j]
        v+=s
    return v
J=det(M);
assert J.degrees()==(25,21,4,0)
def pp(h,ctx=C):
    ds=h.to_dict();g=math.gcd(*(int(v)for v in ds.values()))
    out=ctx.from_dict({k[:len(ctx.gens())]:int(v)//g for k,v in ds.items()})
    return out if out.leading_coefficient()>0 else -out
def strip(h,d,deg):
    q,r=divmod(h,d);assert not r and q.degrees()==deg
    return pp(q)
cross=(t+u-1)*(t+2*u-1)*(2*t+u-1)*(2*t+2*u-1)
A0=strip(Ef,t**7,(10,10,2,0));A1=strip(Er,t**2*u**2,(10,13,2,0))
J0=strip(J,t**4,(21,21,4,0))
G=strip(Ef.resultant(Er,'k'),t**20*u**8*cross**4,(18,18,0,0))
H=strip(A0.resultant(J0,'k'),t**4*u**8*cross**8,(38,26,0,0))
Hr=strip(A1.resultant(J0,'k'),t**16*u**8*cross**8,(26,38,0,0))
TZ=flint.fmpz_mpoly_ctx.get(['t','u']);tt,uu=TZ.gens()
def conv2(p):return TZ.from_dict({ki[:2]:int(v)for ki,v in p.to_dict().items()})
GG,HF,HR0=map(conv2,[G,H,Hr])
HR=TZ.from_dict({(j,i):int(v)for(i,j),v in HF.to_dict().items()})
assert HR==HR0 or HR==-HR0
assert GG==TZ.from_dict({(j,i):int(v)for(i,j),v in GG.to_dict().items()})
print('uniform determinant and marker resultants strip earned guards to G(18,18), Hf(38,26), Hr(26,38)')
def diag(g):
    n=sum(g.degrees());v=[0]*(n+1)
    for (i,j),z in g.to_dict().items():v[i+j]+=int(z)
    return flint.fmpz_poly(v)
assert diag(GG).degree()==32 and diag(HF).degree()==52 and diag(GG).gcd(diag(HF)).degree()==0
print('equal half scales: diagonal gate gcd constant')
S=HF+HR;A,rem=divmod(HF-HR,tt-uu);assert not rem
SC=flint.fmpz_mpoly_ctx.get(['s','v']);s,v=SC.gens();powers=[SC.constant(2),s]
for i in range(2,41):powers.append(s*powers[-1]-v*powers[-2])
def conv(g):
    d=g.to_dict();out=SC.constant(0)
    for (i,j),z in d.items():
        assert d.get((j,i),0)==z
        if i<j:continue
        out+=int(z)*v**j*(powers[i-j] if i>j else 1)
    return out
GS,SS,AA=map(conv,[GG,S,A]);assert [p.degrees()for p in (GS,SS,AA)]==[(18,14),(36,23),(35,22)]
R1=GS.resultant(SS,'v');R2=GS.resultant(AA,'v');gc=R1.gcd(R2)
assert R1.degrees()==(624,0) and R2.degrees()==(606,0)
h0,rem=divmod(gc,(2*s-1)**20);assert not rem and h0.degrees()==(176,0)
P=prim_uni(flint.fmpz_poly([int(h0.to_dict().get((i,0),0))for i in range(177)]))
print('asymmetric invariant resultants degrees624,606; gcd (2s-1)^20 times degree176')
verify_patterns(P,[(13,[9,12,57,98]),(17,[1,7,7,18,54,89]),(19,[27,59,90])])
pr,s0,z0=37,22,21
hp=fm(P,pr);assert hp.degree()==176 and hp(s0)==0 and hp.derivative()(s0)!=0
gs=m2u(GS,pr,1,{0:s0});ss=m2u(SS,pr,1,{0:s0});aa=m2u(AA,pr,1,{0:s0})
assert gs.degree()==14 and ss.degree()==23 and aa.degree()==22
assert aslist(gs.gcd(ss).gcd(aa))==[(-z0)%pr,1]
x=flint.nmod_poly([0,1],pr)
assert x*x-s0*x+z0==(x-21)*(x-1)
def check(t0,u0,k0,R0,H0,remq):
    ef=m2u(Ef,pr,2,{0:t0,1:u0});er=m2u(Er,pr,2,{0:t0,1:u0});je=m2u(J,pr,2,{0:t0,1:u0})
    assert ef.degree()==er.degree()==2 and aslist(ef.gcd(er).gcd(je))==[(-k0)%pr,1]
    xs=[t0,2*t0%pr,(1-u0)%pr,(1-2*u0)%pr]
    assert t0 and u0 and k0 and len(set(xs))==4
    delta=math.prod((xs[i]-xs[j])%pr for i in range(4)for j in range(i))%pr;assert delta
    RF=m2u(R,pr,3,{0:t0,1:u0,2:k0})*pow(delta,-1,pr)
    assert aslist(RF)==R0
    DD=Df(x);assert DD.degree()==5 and DD.gcd(DD.derivative()).degree()==0
    d,ir,_=RF.xgcd(DD);assert d.degree()==0
    Z=(42*x*x*(1-x)**2*DD.derivative()*ir*pow(int(d[0]),-1,pr))%DD
    p0,q0=xs[1],xs[3]
    assert Z(p0) and DD(p0) and DD(q0)
    sig=int(DD(p0))*pow(132*int(Z(p0))%pr,-1,pr)%pr
    H5=DD*pow(132,-1,pr)-sig*Z
    assert aslist(H5)==H0 and int(H5(q0))==remq and remq
    print('ordered good place t,u,k',t0,u0,k0,'inactive H5(q) residual',remq)
check(21,1,29,[29,36,17,15],[24,1,24,24,5,1],27)
check(1,21,31,[11,19,20,25],[25,23,10,34,18,1],21)
print('uniform both-fresh exactly-two complete middle pairs excluded; complete uniform both-fresh exit')
