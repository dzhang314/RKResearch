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
CQ=flint.fmpq_mpoly_ctx.get(['t','u','k','z','w','X']);tq,uq,kq,zq,wq,Y=CQ.gens();pq=2*tq;rq=1-uq;qq=1-2*uq;aq=tq*zq;cq=1-uq*wq
f=Y*(Y-tq)*(Y-pq)*(Y-aq);g=(1-Y)*(Y-rq)*(Y-qq)*(Y-cq)
def intX(h,K):
    d={}
    for key,v in h.to_dict().items():
        l=key[-1]
        if K==0:kk=key[:-1]+(0,);d[kk]=d.get(kk,flint.fmpq(0))+v/(l+1)
        else:d[key[:-1]+(l+K,)]=v/math.prod(range(l+1,l+K+1))
    return CQ.from_dict(d)
I3=intX(g*intX(f,3),0)
den=math.lcm(*(int(v.q)for v in I3.to_dict().values()));I3=pp(C.from_dict({key:int(v.p)*(den//int(v.q))for key,v in I3.to_dict().items()}))
assert I3.degrees()==(3,3,0,1,1,0)

UZ=flint.fmpz_mpoly_ctx.get(['u','w']);uu,ww=UZ.gens()
def up(h):
    d=h.to_dict();assert all(key[0]==key[2]==key[3]==key[5]==0 for key in d)
    g=math.gcd(*(int(v)for v in d.values()));out=UZ.from_dict({(kk[1],kk[4]):int(v)//g for kk,v in d.items()})
    return out if out.leading_coefficient()>0 else -out
def uni(h):
    assert h.degrees()[1]==0
    return prim_uni(flint.fmpz_poly([int(h.to_dict().get((i,0),0))for i in range(h.degrees()[0]+1)]))
A=pp(Rf.resultant(I3,'z'));B=pp(S0.resultant(I3,'z'));C0=pp(H.resultant(I3,'z'))
assert A.degrees()==(14,12,0,0,4,0) and B.degrees()==(8,10,0,0,4,0) and C0.degrees()==(11,13,0,0,6,0)
RR=up(Rr)
F1=up(A.resultant(B,'t'))
assert F1.degrees()==(236,88)
T1=uni(F1.resultant(RR,'w'));assert T1.degree()==1120
print('both-repeat I3 zero first exact u-resultant degree1120')
F2=up(B.resultant(C0,'t'));assert F2.degrees()==(214,92)
T2=uni(F2.resultant(RR,'w'));assert T2.degree()==1024
print('both-repeat I3 zero second exact u-resultant degree1024')
G=prim_uni(T1.gcd(T2));assert G.degree()==420
def cz(P,j):return C.from_dict({(i,h,k,0,w,l):int(v)for(i,h,k,z,w,l),v in P.to_dict().items()if z==j})
I0,I1=cz(I3,0),cz(I3,1)
DJ=up(I0.resultant(I1,'t'));DP=uni(DJ.resultant(RR,'w'));assert DP.degree()==70
assert G==prim_uni(DP**6)
unit,fac=DP.factor();assert sorted((h.degree(),e)for h,e in fac)==[(14,1),(56,1)]
POLS={p.degree():prim_uni(p)for p,e in fac}
assert prim_uni(POLS[14]*POLS[56])==DP
print('exact common gcd: degree420, sixth power of degree14 times degree56; no other strata')
verify_patterns(POLS[14],[(13,[1,3,10]),(19,[14])])
verify_patterns(POLS[56],[(13,[56])])
for d,pr,t0,u0,z0,w0,k0 in [(14,13,0,7,None,4,None),(56,17,11,14,16,14,3)]:
    f=fm(POLS[d],pr);assert f.degree()==d and f(u0)==0 and f.derivative()(u0)!=0
    rr=m2u(RR,pr,1,{0:u0});ff=m2u(F1,pr,1,{0:u0});gg=m2u(F2,pr,1,{0:u0})
    assert rr.degree()==4 and aslist(rr.gcd(ff).gcd(gg))==[(-w0)%pr,1]
    at=m2u(A,pr,0,{1:u0,4:w0});bt=m2u(B,pr,0,{1:u0,4:w0});ct=m2u(C0,pr,0,{1:u0,4:w0})
    assert (at.degree(),bt.degree(),ct.degree())==(14,8,11)
    gt=at.gcd(bt).gcd(ct)
    assert aslist(gt)==([0,0,1] if d==14 else [12,6,1,1])
    assert aslist(gt//gt.gcd(gt.derivative()))==[(-t0)%pr,1]
    rf=m2u(Rf,pr,3,{0:t0,1:u0,4:w0});ss=m2u(S0,pr,3,{0:t0,1:u0,4:w0});hh=m2u(H,pr,3,{0:t0,1:u0,4:w0});ii=m2u(I3,pr,3,{0:t0,1:u0,4:w0})
    assert rf.degree()==4 and ss.degree()==2 and hh.degree()==3 and not ii
    gz=rf.gcd(ss).gcd(hh).gcd(ii)
    if d==14:
        assert gz.degree()==0
        print('degree14: integral u7,w4,t0 at 13; I3 identically zero, original z gcd one')
        continue
    assert aslist(gz)==[(-z0)%pr,1]
    ff=m2u(Gf0,pr,2,{0:t0,1:u0,3:z0,4:w0});gg=m2u(Gr0,pr,2,{0:t0,1:u0,3:z0,4:w0})
    assert ff.degree()==1 and gg.degree()==1 and aslist(ff.gcd(gg))==[(-k0)%pr,1]
    RF=m2u(R,pr,5,{0:t0,1:u0,2:k0,3:z0,4:w0});assert aslist(RF)==[7,3,13,2]
    x=flint.nmod_poly([0,1],pr);DD=Df(x);assert DD.degree()==5
    J4=(x-2*t0)*(x-t0*z0)*(x-(1-2*u0))*(x-(1-u0*w0));K=(42*x*x*(1-x)**2*DD.derivative())%DD
    cols=[RF*J4*x**j%DD for j in range(2)]+[K]
    M=flint.nmod_mat([[int(v[i])for v in cols]for i in range(5)],pr)
    assert M.tolist()==[[1,1,14],[10,15,1],[13,11,2],[13,2,11],[13,3,3]] and M.rank()==3
    print('degree56: integral u14,w14,t11,z16,k3 at17; I3 identically zero, inactive rank3')
print('uniform BOTH-repeat chart with actual I3=0 excluded, including lost linear coefficient')
