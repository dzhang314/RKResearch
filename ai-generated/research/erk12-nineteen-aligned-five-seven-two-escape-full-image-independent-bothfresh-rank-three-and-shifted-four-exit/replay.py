import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-zero-pool-both-repeat-no-cross-exit"))
import flint,math,itertools
from gates import Df,prim_uni,aslist,m2u,fm,verify_patterns
Q=flint.fmpq_mpoly_ctx.get(['t','u','X']);t,u,X=Q.gens()
C=flint.fmpz_mpoly_ctx.get(['t','u']);T,U=C.gens()
def cv(P):
    d=P.to_dict();den=math.lcm(*(int(v.q)for v in d.values()))
    assert all(k[2]==0 for k in d)
    c={k[:2]:int(v.p)*(den//int(v.q))for k,v in d.items()}
    g=math.gcd(*c.values());return C.from_dict({k:v//g for k,v in c.items()})
def it(P):
    ds={}
    for(i,j,k),v in P.to_dict().items():ds[(i,j,0)]=ds.get((i,j,0),0)+v/(k+1)
    return Q.from_dict(ds)
n=3960*t*t*u*u-1320*t*t*u+132*t*t-1760*t*u*u+528*t*u-48*t+220*u*u-60*u+5
L=10560*t*t*u*u-3960*t*t*u+440*t*t-3960*t*u*u+1320*t*u-132*t+440*u*u-132*u+12
f=X**2*(X-2*t)**2
eta=[it((X*L-n)*f*(1-X)**(j+1))/(j+1)for j in range(1,6)]
r=[[(j+1)*eta[j-1],j*eta[j-2],j*(2*u)**(j-1)]for j in range(2,6)]
det=lambda A:sum((-1)**sum(f[i]>f[j]for i in range(3)for j in range(i+1,3))*math.prod(A[i][j]for i,j in enumerate(f))for f in itertools.permutations(range(3)))

g=(1-X)**2*(1-X-2*u)**2
def J(h,k):
    return Q.from_dict({a[:-1]+(a[-1]+k,):v/math.prod(range(a[-1]+1,a[-1]+k+1))for a,v in h.to_dict().items()})
I0,I1=it(g*J(f,2)),it(g*J(X*f,2))
scale=I0.to_dict()[0,0,0]/12;assert scale>0 and I0==scale*L and I1==scale*n
P=[]
for ids in itertools.combinations(range(4),3):
    a=cv(det([r[i]for i in ids]))
    b,r0=divmod(a,U**(min(ids)+1));assert not r0
    P.append(b)
assert [a.degrees()for a in P]==[(8,6),(8,7),(8,7),(8,6)]
Fs=[]
for i,j in itertools.combinations(range(4),2):
    q=P[i].resultant(P[j],'u')
    Fs.append(prim_uni(flint.fmpz_poly([q.to_dict().get((k,0),0)for k in range(q.degrees()[0]+1)])))
assert [a.degree()for a in Fs]==[104,104,96,112,104,104]
G=Fs[0]
for P0 in Fs[1:]:G=G.gcd(P0)
P8=flint.fmpz_poly([10,-420,7841,-84040,560956,-2370808,6174520,-9060480,5749920])
P48,rr=divmod(G,P8**4)
assert not rr and P48.degree()==48 and G==prim_uni(P8**4*P48)
print('bothfresh shifted pair: six exact t-resultants degrees 104,104,96,112,104,104; common P8^4*P48')
verify_patterns(P8,[(19,[8])])
verify_patterns(P48,[(13,[6,42]),(19,[3,8,37])])

pr=17;xx=flint.nmod_poly([0,1],pr)
def u_gcd(Pt,t0,u0,power):
    K=fm(Pt,pr)
    assert K.degree()==Pt.degree() and K(t0)==0 and K.derivative()(t0)!=0
    ups=[m2u(p,pr,1,{0:t0})for p in P]
    assert [q.degree()for q in ups]==[6,7,7,6]
    R=ups[0]
    for q in ups[1:]:R=R.gcd(q)
    assert R==(xx-u0)**power
u_gcd(P8,11,10,2)
mod=flint.fmpq_poly(P8)
def coeff(P,j):return flint.fmpq_poly([P.to_dict().get((i,j,0),0)for i in range(P.degrees()[0]+1)])
lc=[coeff(L,j)for j in range(3)];nc=[coeff(n,j)for j in range(3)]
a=(nc[2]*lc[1]-lc[2]*nc[1])%mod
b=(nc[2]*lc[0]-lc[2]*nc[0])%mod
gcd,inv,_=a.xgcd(mod)
assert gcd.degree()==0 and gcd[0]
U0=(-b*inv/gcd[0])%mod
assert U0 and all(not sum(v*U0**j for j,v in enumerate(c))%mod for c in (lc,nc))
assert int(U0.denom())%pr and int(fm(U0.numer(),pr)(11))*pow(int(U0.denom()),-1,pr)%pr==10
# Explicitly replay the order2 membership for each true equation.
for W in P:
    s=flint.fmpq_poly([0]);d=flint.fmpq_poly([0])
    for (i,j),v in W.to_dict().items():
        q=int(v)*flint.fmpq_poly([0]*i+[1])
        s=(s+q*U0**j)%mod
        if j:d=(d+q*j*U0**(j-1))%mod
    assert not s and not d
print('P8: exact common root of n,l has multiplicity at least two in all four gates, residue upper bound two')

t0,u0=14,10
u_gcd(P48,t0,u0,1)
def ev(P):
    return sum(int(v.p)*pow(int(v.q),-1,pr)*pow(t0,i,pr)*pow(u0,j,pr)
               for(i,j,k),v in P.to_dict().items())%pr
assert (ev(n),ev(L))==(6,10)
a,b=[tuple(ev(q)for q in row)for row in r[:2]]
d=(a[1]*b[2]-b[1]*a[2])%pr;assert d
nu=(a[0]*b[2]-b[0]*a[2])*pow(d,-1,pr)%pr
gamma=(a[1]*b[0]-b[1]*a[0])*pow(d,-1,pr)%pr
assert (nu,gamma)==(10,16)
ee=[ev(q)for q in eta]
qv=[2-40*nu,360*nu,-1200*nu,1650*nu,-792*nu]
rho=(1-sum(a*b for a,b in zip(ee,qv))*pow(gamma,-1,pr))%pr
assert rho==12
pp=2*u0
hh=rho*(20*u0-2)-u0*(660*pp**4-1320*pp**3+900*pp*pp-240*pp+20)
kk=(rho*(rho-1)+2*hh)*pow(4,-1,pr)%pr
assert kk
HH=(xx-u0)*(xx-pp)*(kk*xx*xx-u0*hh*xx+rho*u0*u0)
FF=HH+int(HH[0])*Df(xx)
FC=xx*HH
assert not FF[0] and not FC[0]
W=FC-nu*FF
assert sum(ee[j]*int(W[j+1])for j in range(5))%pr==4
print('P48: p17 t14,u10,lambda4, opposite nu10,rho12; actual hull-advance residual is 4')
print('bothfresh shifted-end pair opposite an extremal fresh pair is impossible')
