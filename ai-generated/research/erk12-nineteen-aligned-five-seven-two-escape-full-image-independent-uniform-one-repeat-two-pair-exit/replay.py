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

def strip(h,d,deg):
    q,r=divmod(h,d);assert not r and q.degrees()==deg
    return pp(q)
cross=(t+u-1)*(t+2*u-1)*(2*t+u-1)*(2*t+2*u-1)
Ef0=strip(Ef,t**7,(10,10,2,0,0))
G0=strip(G,t*u*(w-1),(5,5,1,2,0))
S=Ef0.resultant(G0,'k')
S0=strip(S,t*u**2*cross**2,(9,8,0,4,0))

# Two middle complete pairs => all inactive labels paired; active singleton hull H_f3*(X-r)*(X-nu).
# Required F(X)(X-r)*(X-nu) in R P2 + D, hence 6-column determinant.
F=X*X*(p-X);L=F*(X-r)
cols=[R*X**j for j in range(3)]+[D(X),L,X*L]
def cx(P,j):return C.from_dict({(i,h,k,w,0):int(v)for (i,h,k,w,l),v in P.to_dict().items()if l==j})
def det(A):
    n=len(A);v=C.constant(0)
    for p in itertools.permutations(range(n)):
        s=C.constant((-1)**sum(p[i]>p[j]for i in range(n)for j in range(i+1,n)))
        for i,j in enumerate(p):s*=A[i][j]
        v+=s
    return v
J=det([[cx(c,i)for c in cols]for i in range(6)])

J0=strip(J,t**5*u*(t+u-1)*(t+2*u-1)*(2*t+2*u-1),(11,13,3,0,0))
U=Ef0.resultant(J0,'k');V=Rr.resultant(S0,'w')
assert U.degrees()==(46,44,0,0,0) and V.degrees()==(36,40,0,0,0)
H13=24*t*u*u-36*t*u+15*t+24*u**3-48*u*u+36*u-10
H23=12*t*t*u-10*t*t+24*t*u*u-36*t*u+15*t+12*u**3-24*u*u+18*u-5
H20=strip(U,t**3*u**4*cross**4*(2*t+u-1)**2*H13*H23**2,(20,13,0,0,0))
TZ=flint.fmpz_mpoly_ctx.get(['t','u']);tt,uu=TZ.gens();VV=pp(V,TZ)
FAM={};POLS={}
for h,degrees in [(H13,[20,104]),(H23,[38,122]),(H20,[4,454,710])]:
    HH=pp(h,TZ);T=HH.resultant(VV,'u')
    assert T.degrees()[0]==sum(degrees) and T.degrees()[1]==0
    unit,fac=T.factor();q0=TZ.constant(unit)
    for hp,e in fac:
        assert e==1;q0*=hp
        d=hp.degrees()[0];POLS[d]=prim_uni(flint.fmpz_poly([int(hp.to_dict().get((i,0),0))for i in range(d+1)]));FAM[d]=HH
    assert q0==T and sorted(hp.degrees()[0]for hp,e in fac)==degrees
print('two-pair span gate resultant families: degrees124 (20,104),160 (38,122),1168 (4,454,710)')

def field_guard(P,HH):
    mod=flint.fmpq_poly(P)
    def tr(a):
        while a and not a[-1]:a.pop()
        return a
    def inv(a):g,q,_=a.xgcd(mod);assert g.degree()==0;return(q/g[0])%mod
    def norm(a):
        a=tr(a)
        if not a:return []
        iv=inv(a[-1]);return[(b*iv)%mod for b in a]
    def qr(a,b):
        a=a[:];b=norm(b);quot=[flint.fmpq_poly([0])for _ in range(max(0,len(a)-len(b)+1))]
        while len(a)>=len(b) and a:
            c=a[-1];sh=len(a)-len(b);quot[sh]=c
            for i,q in enumerate(b):a[i+sh]=(a[i+sh]-c*q)%mod
            tr(a)
        return tr(quot),a
    def gcd(a,b):
        a=norm(a);b=norm(b)
        while b:a,b=b,norm(qr(a,b)[1])
        return norm(a)
    def ev(h):
        d=[{}for _ in range(h.degrees()[1]+1)]
        for (i,j),v in h.to_dict().items():d[j][i]=int(v)
        return tr([flint.fmpq_poly([dd.get(i,0)for i in range(max(dd,default=0)+1)])%mod for dd in d])
    g=gcd(ev(HH),ev(VV));rg=norm(qr(g,gcd(g,[i*g[i]for i in range(1,len(g))]))[0])
    guard=tt*uu*(tt+uu-1)*(tt+2*uu-1)*(2*tt+uu-1)*(2*tt+2*uu-1)*Df(2*tt)*Df(2*uu)
    return len(g)-1,len(rg)-1,gcd(rg,ev(guard))==rg



assert field_guard(POLS[4],FAM[4])==(1,1,True)
print('degree4 exceptional factor: exact u radical divides nonzero early guard')
PAT={
20:[(13,[2,4,14]),(23,[6,14]),(53,[1,19])],
104:[(19,[1,4,4,5,90]),(23,[1,32,34,37]),(31,[2,16,33,53])],
38:[(13,[7,31]),(23,[3,8,11,16])],
122:[(13,[1,3,5,7,106]),(19,[1,1,2,6,16,23,73]),(23,[2,15,16,22,22,45]),(37,[1,2,3,19,39,58])],
454:[(13,[1,1,6,8,10,155,273]),(23,[1,2,5,7,20,82,337]),(29,[1,9,10,434]),(31,[23,192,239])],
710:[(23,[1,1,2,38,75,593]),(29,[2,3,7,46,285,367]),(31,[1,3,4,8,15,34,83,181,381]),(37,[1,53,96,560])]
}
for d in [20,104,38,122,454,710]:
    print('degree',d,'irreducibility partitions')
    verify_patterns(POLS[d],PAT[d])
def place(d,pr,t0,u0,w0,k0,Mexpected):
    P=POLS[d];HH=FAM[d]
    f=fm(P,pr);assert f.degree()==d and f(t0)==0 and f.derivative()(t0)!=0
    hm=m2u(HH,pr,1,{0:t0});vm=m2u(VV,pr,1,{0:t0})
    assert hm.degree()==HH.degrees()[1] and vm.degree()==40 and aslist(hm.gcd(vm))==[(-u0)%pr,1]
    rr=m2u(Rr,pr,3,{0:t0,1:u0});ss=m2u(S0,pr,3,{0:t0,1:u0})
    assert rr.degree()==4 and aslist(rr.gcd(ss))==[(-w0)%pr,1]
    ef=m2u(Ef0,pr,2,{0:t0,1:u0});gf=m2u(G0,pr,2,{0:t0,1:u0,3:w0});jj=m2u(J0,pr,2,{0:t0,1:u0})
    gk=ef.gcd(gf).gcd(jj)
    if d==38:
        assert ef.degree()==1 and gf.degree()==0 and jj.degree()==2 and gk.degree()==0
        RF=m2u(R.derivative('k'),pr,4,{0:t0,1:u0,2:0})
        assert aslist(RF)==[0,10,34,2]
    elif k0 is None:
        assert gk.degree()==0 and (ef.degree()==2 or gf.degree()==1 or jj.degree()==3)
        print('degree',d,'integral k has no common root at',pr,t0,u0,w0)
        return
    else:
        assert ef.degree()==2 and aslist(gk)==[(-k0)%pr,1]
        RF=m2u(R,pr,4,{0:t0,1:u0,2:k0})
    x=flint.nmod_poly([0,1],pr);DD=Df(x);assert DD.degree()==5
    J3=(x-2*t0)*(x-(1-2*u0))*(x-(1-u0*w0));K=(42*x*x*(1-x)**2*DD.derivative())%DD
    cols=[RF*J3*x**j%DD for j in range(3)]+[K];M=flint.nmod_mat([[int(c[i])for c in cols]for i in range(5)],pr)
    assert M.tolist()==Mexpected and M.rank()==4
    print('degree',d,'inactive rank4 at',pr,t0,u0,w0,('k infinity' if d==38 else k0))
M20=[[2,14,11,14],[6,11,15,1],[0,3,5,2],[11,16,1,11],[12,7,8,3]]
M104=[[6,8,10,4],[0,2,3,4],[9,11,6,1],[6,1,1,3],[3,7,12,5]]
M38=[[13,38,28,40],[37,32,11,4],[1,5,30,28],[12,40,10,18],[14,6,14,32]]
place(20,17,5,1,1,0,M20);place(104,13,9,7,7,3,M104);place(454,13,9,7,7,3,M104)
place(710,13,10,3,6,None,None);place(122,31,23,3,21,None,None);place(38,41,8,25,38,None,M38)
print('uniform one-repeat with two complete middle pairs excluded')
