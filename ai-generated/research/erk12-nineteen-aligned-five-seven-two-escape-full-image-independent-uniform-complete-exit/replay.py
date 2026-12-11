import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-zero-pool-both-repeat-no-cross-exit"))
import flint,itertools,math
from gates import fm,m2u,linr,aslist,Df,prim_uni,verify_patterns
C=flint.fmpz_mpoly_ctx.get(['t','u','k','z','w','X']);t,u,k,z,w,X=C.gens();p=2*t;r=1-u;q=1-2*u;a=t*z;c=1-u*w
D=lambda x:132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
xs=[t,p,r,q];ys=[t**3,-4*t**3,k,-4*k]
Delta=math.prod(xs[i]-xs[j] for i in range(4)for j in range(i))
R=C.constant(0)
for i,h in enumerate(xs):
    den=math.prod(h-v for j,v in enumerate(xs)if i!=j)
    quot,rem=divmod(Delta,den);assert not rem
    R+=ys[i]*quot*math.prod(X-v for j,v in enumerate(xs)if i!=j)
def ev(P,y):
    d={}
    for key,v in P.to_dict().items():
        l=key[-1];q=C.from_dict({key[:-1]+(0,):int(v)})
        if l:q*=y**l
        for kk,v0 in q.to_dict().items():d[kk]=d.get(kk,0)+int(v0)
    return C.from_dict(d)
def pp(h,ctx=C):
    d=h.to_dict();g=math.gcd(*(int(v)for v in d.values()));out=ctx.from_dict({ki[:len(ctx.gens())]:int(v)//g for ki,v in d.items()});return out if out.leading_coefficient()>0 else -out
def strip(h,d):
    qq,rr=divmod(h,d);assert not rr;return pp(qq)
Gf=ev(R,a)-Delta*t**3*z*z*(2-z);Gr=ev(R,c)-Delta*k*w*w*(2-w)
Rf,rem=divmod(16*D(a)-z**3*(3*z*z-15*z+20)*D(2*t),z-2);assert not rem
Rr,rem=divmod(16*D(u*w)-w**3*(3*w*w-15*w+20)*D(2*u),w-2);assert not rem
Gf0=strip(Gf,t**3*(z-1));Gr0=strip(Gr,t*u*(w-1));cross=(t+u-1)*(t+2*u-1)*(2*t+u-1)*(2*t+2*u-1)
S=Gf0.resultant(Gr0,'k')
S0=strip(S,t*u*cross);assert S0.degrees()==(4,4,0,2,2,0)
Bi=[[1680,-30240,151200,-277200,166320],[-30240,529200,-2570400,4573800,-2661120],[151200,-2570400,12146400,-21067200,11975040],[-277200,4573800,-21067200,35758800,-19958400],[166320,-2661120,11975040,-19958400,10977120]]
BJ=flint.fmpq_mat([[flint.fmpq(math.factorial(i)*math.factorial(j),math.factorial(i+j+2))for j in range(1,6)]for i in range(1,6)])
assert BJ*flint.fmpq_mat(Bi)==flint.fmpq_mat([[int(i==j)for j in range(5)]for i in range(5)])
def ell(t,z):
    vals=[]
    for i in range(1,6):
        h,rem=divmod(t**i*(16*z**i-2**i*z**3*(3*z*z-15*z+20)),t*z*(z-2));assert not rem
        vals.append(h)
    return vals
lf,lr=ell(t,z),ell(u,w)
v=[sum((Bi[j][i]*lr[i]for i in range(5)),C.constant(0))for j in range(5)]
pi=pp(sum((v[j]*X**(j+1)for j in range(5)),C.constant(0)))
H=pp(sum((lf[j]*v[j]for j in range(5)),C.constant(0)))
assert H.degrees()==(4,4,0,3,3,0)

L0=strip(D(p)*ev(pi,t)-D(t)*ev(pi,p),t)
A=pp(Rf.resultant(S0,'z'));C0=pp(S0.resultant(H,'z'))
assert L0.degrees()==(8,4,0,0,3,0)
assert A.degrees()==(20,16,0,0,8,0) and C0.degrees()==(16,20,0,0,12,0)
def shift(P,off):
    d={}
    for key,v in P.to_dict().items():
        j=int(key[4])
        for k in range(j+1):
            kk=key[:4]+(k,)+key[5:];d[kk]=d.get(kk,0)+int(v)*math.comb(j,k)*off**(j-k)
    return C.from_dict(d)
def sw(P):return max(3*int(key[1])-5*int(key[4])for key in P.to_dict())
def nw(P):return max(int(key[1])-int(key[4])for key in shift(P,4).to_dict())
def limit(P,small):
    d={}
    g=sw(P) if small else max(int(key[1])-int(key[4])for key in P.to_dict())
    for key,v in P.to_dict().items():
        i0=int(key[1]);j0=int(key[4])
        assert key[0]==key[2]==key[3]==key[5]==0
        if (3*i0-5*j0 if small else i0-j0)==g:d[j0]=d.get(j0,0)+int(v)
    return flint.fmpz_poly([d.get(j,0)for j in range(max(d)+1)])
assert Rr.degrees()==(0,5,0,0,4,0)
assert max(int(key[1])for key in Rr.to_dict()if key[4]==4)==5
assert sw(Rr)==0 and limit(Rr,True)==flint.fmpz_poly([8,0,0,42240])
Rs=shift(Rr,4)
assert max(int(key[1])-int(key[4])for key in Rs.to_dict())==4
assert limit(Rs,False)==flint.fmpz_poly([675840,-675840])
assert [sw(h)for h in [L0,A,C0]]==[2,24,22]
assert [nw(h)for h in [L0,A,C0]]==[3,16,18]
# t-resultant w-degree bounds by bihomogeneity in coefficient blocks.
m1=20*3+8*8;m2=16*3+8*12;assert (m1,m2)==(124,144)
# u→∞: three roots w=O(u^(-5/3)), one w=4+O(1/u).
# Product formula with lc(Rr) of u-degree5 bounds the exact integer resultants.
deg1=5*m1+20*sw(L0)+8*sw(A)+20*nw(L0)+8*nw(A)
deg2=5*m2+16*sw(L0)+8*sw(C0)+16*nw(L0)+8*nw(C0)
assert (deg1,deg2)==(1040,1120)
print('exact Rr scaled root limits and weighted support bounds; integer nested degree caps1040,1120')
pr=29;MC=flint.nmod_mpoly_ctx.get(['t','u','w'],pr)
def mc(P):
    assert all(key[2]==key[3]==key[5]==0 for key in P.to_dict())
    return MC.from_dict({(int(key[0]),int(key[1]),int(key[4])):int(v)%pr for key,v in P.to_dict().items()})
l=mc(L0);a=mc(A);c=mc(C0);r=mc(Rr)
assert [h.degrees()[0]for h in [l,a,c]]==[8,20,16] and r.degrees()[2]==4
F1=l.resultant(a,'t');F2=l.resultant(c,'t')
assert F1.degrees()[2]==m1 and F2.degrees()[2]==m2
T1=F1.resultant(r,'w');T2=F2.resultant(r,'w')
def toU(h):
    assert h.degrees()[0]==h.degrees()[2]==0
    return flint.nmod_poly([int(h.to_dict().get((0,j,0),0))for j in range(h.degrees()[1]+1)],pr)
p1=toU(T1);p2=toU(T2)
assert (p1.degree(),p2.degree())==(deg1,deg2)
g,x,y=p1.xgcd(p2);assert g==flint.nmod_poly([1],pr) and p1*x+p2*y==g
print('mod29 original t,w leaders retained; nested degrees1040,1120 attain exact caps; Bezout gcd one')
print('uniform both-repeat nonzero three-step payment excluded; complete uniform independent-marker exit')
