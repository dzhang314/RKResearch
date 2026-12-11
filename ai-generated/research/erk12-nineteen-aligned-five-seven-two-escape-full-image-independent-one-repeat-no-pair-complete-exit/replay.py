import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-zero-pool-both-repeat-no-cross-exit"))
import flint,math,itertools
from gates import *
C=flint.fmpz_mpoly_ctx.get(['t','u','w']);t,u,w=C.gens()
I=lambda z:C.constant(z)
p=2*t
Dder=lambda x:660*x**4-1320*x**3+900*x**2-240*x+20
def det(a):
    n=len(a);return sum((-1)**sum(f[i]>f[j]for i in range(n)for j in range(i+1,n))*math.prod(a[i][j]for i,j in enumerate(f))for f in itertools.permutations(range(n)))
def cof(rows):
    return [(-1)**j*det([[v for i,v in enumerate(r)if i!=j]for r in rows])for j in range(5)]
def conv(a,b):
    R=[I(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):R[i+j]=R[i+j]+x*y
    return R
def J(a,n=1):
    # all grades below allowed denominators have divide 2520.
    d=[math.prod(range(j+1,j+n+1)) for j in range(len(a))]
    assert all(2520%v==0 for j,v in enumerate(d) if a[j])
    return [I(0)]*n+[x*(2520//v) for x,v in zip(a,d)]
DLCM=math.factorial(12)
M=[[DLCM*math.factorial(i)*math.factorial(j)//math.factorial(i+j+1)for j in range(7)]for i in range(1,6)]
assert all(DLCM*math.factorial(i)*math.factorial(j)%math.factorial(i+j+1)==0 for i in range(1,6) for j in range(7))
def moments(a):
    return [sum(v*M[i][j] for j,v in enumerate(a))for i in range(5)]
f=[I(0),I(0),p*p,-2*p,I(1)]
g=conv(conv(conv([I(0),I(1)],[-u,I(1)]),[-2*u,I(1)]),[-u*w,I(1)])
wr=lambda j:16*w**j-(2**j)*w**3*(3*w*w-15*w+20)
ellr=[]
for j in range(1,6):
    h,d=divmod(wr(j),w*(w-2));assert not d;ellr.append(u**(j-1)*h)
Br=flint.fmpq_mat([[flint.fmpq(math.factorial(i)*math.factorial(j),math.factorial(i+j+2))for j in range(1,6)]for i in range(1,6)]).inv()
assert all(Br[j,i].q==1 for j in range(5) for i in range(5))
pi=[sum(int(Br[j,i])*ellr[i] for i in range(5))for j in range(5)]
dp=sum((j+1)*v*p**j for j,v in enumerate(pi));p0=pi[0]
ellf=[p0-dp]+[p0*j*p**(j-1)for j in range(2,6)]
df=cof(list(map(moments,[J(f),[I(0)]+J(f),J(f,2)]))+[ellr])
er=cof(list(map(moments,[J(g),[I(0)]+J(g),J(g,2)]))+[ellf])
def content(F):
    g=F[0]
    for v in F[1:]:g=g.gcd(v)
    return g
def primitive(h):
    c=math.gcd(*map(int,h.to_dict().values()))
    return h//c

def prim(h):
    return h//math.gcd(*map(int,h.to_dict().values()))

rootd,roote=content(df),content(er)
assert prim(rootd)==t*t
E,rE=divmod(prim(roote),t*u*u)
assert not rE and E.degrees()==(3,6,3)
df=[z//rootd for z in df]
er=[z//roote for z in er]
print('supported covectors: forward cofactor content t^2, reflected content t u^2 E; E degrees (3,6,3)')
B0=[[M[i][j+1] for j in range(5)]for i in range(5)]
BC=[[M[i][j+2] for j in range(5)]for i in range(5)]
Psi=prim(sum(df[i]*B0[i][j]*er[j]for i in range(5)for j in range(5)))
r0,rc=[[sum(df[i]*mat[i][j]for i in range(5))for j in range(5)]for mat in [B0,BC]]
EAraw=[moments(z)for z in [J(g),[I(0)]+J(g),J(g,2)]]
K=prim(det(EAraw+[r0,rc]))
assert Psi.degrees()==(3,8,6) and K.degrees()==(6,16,9)
q,rk=divmod(K,u*u);assert not rk and q.degrees()==(6,14,9)
print('necessary support test K=0 and E Psi=0, degrees K=(6,16,9) Psi=(3,8,6)')

# Causal three-step payment and exact reflected repeat-marker condition.
Q=flint.fmpq_mpoly_ctx.get(['t','u','w','X']);tq,uq,wq,X=Q.gens()
pq=2*tq;rq=1-uq;qq=1-2*uq;aq=1-uq*wq
J3=X**7/210-pq*X**6/60+pq**2*X**5/60
h0=(1-X)*(X-rq)*(X-qq)*(X-aq)*J3
hi={}
for (i,j,k,l),v in h0.to_dict().items():hi[i,j,k]=hi.get((i,j,k),flint.fmpq(0))+v/(l+1)
dl=math.lcm(*(int(v.q)for v in hi.values()))
H=prim(C.from_dict({k:int(v.p)*(dl//int(v.q)) for k,v in hi.items()}))
assert H.degrees()==(2,3,1)
R0=16*Df(u*w)-w**3*(3*w*w-15*w+20)*Df(2*u)
R,Rrem=divmod(R0,w-2);assert not Rrem and R.degrees()==(0,5,4)

TZ=flint.fmpz_mpoly_ctx.get(['t','u'])
def bivar(r):
    assert r.degrees()[2]==0
    return TZ.from_dict({k[:2]:v for k,v in prim(r).to_dict().items()})
def univar(r):
    assert r.degrees()[1]==0
    return prim_uni(flint.fmpz_poly([int(r.to_dict().get((i,0),0))for i in range(int(r.degrees()[0])+1)]))
G=bivar(R.resultant(H,'w'))
F_E,F_I,F_K=[bivar(P.resultant(H,'w'))for P in (E,Psi,K)]
assert G.degrees()==(8,14)
assert [z.degrees()for z in (F_E,F_I,F_K)]==[(9,13),(15,22),(24,37)]
print('w projections', [z.degrees()for z in (F_E,F_I,F_K)],flush=True)
T_E,T_I,T_K=[univar(F.resultant(G,'u'))for F in (F_E,F_I,F_K)]
assert (T_E.degree(),T_I.degree(),T_K.degree())==(230,386,632)
print('actual projections t-degrees E,Psi,K:',T_E.degree(),T_I.degree(),T_K.degree())
x=flint.fmpz_poly([0,1])
P24=24*x*x-9*x+1
P30=30*x*x-10*x+1
P44=44*x*x-12*x+1
P8=flint.fmpz_poly([16,-672,12638,-138160,956725,-4286590,12126400,-19819800,14374800])
assert prim_uni(T_K.gcd(T_E))==P24*P30**3*P44**12*P8**12
assert prim_uni(T_K.gcd(T_I))==P24**4*P30**8*P44**24*P8**24
assert all(int(P[1])**2<4*int(P[2])*int(P[0])for P in (P24,P30,P44))
print('two exact gcds degrees128 and264: three no-real quadratics and P8 only')
verify_patterns(P8,[(13,[4,4]),(29,[2,6])])
pr,t0,u0=19,17,14
Pm=fm(P8,pr);assert Pm.degree()==8 and Pm(t0)==0 and Pm.derivative()(t0)!=0
Gm,Em,Im,Km=[m2u(F,pr,1,{0:t0})for F in (G,F_E,F_I,F_K)]
assert Gm.degree()==14
x=flint.nmod_poly([0,1],pr)
assert Gm.gcd(Em).gcd(Km)==(x-u0)**3
assert Gm.gcd(Im).gcd(Km)==(x-u0)**4
Hr,Rr,Kr=[m2u(F,pr,2,{0:t0,1:u0})for F in (H,R,K)]
assert not Hr and Rr.degree()==4 and Rr.gcd(Kr).degree()==0
print('P8: p19 t17 forces u14, both branches; H identically zero in reduction, original repeat and K gcd1')
print('no complete middle pair with one fresh and one repeated inlet impossible in the scoped chart')
