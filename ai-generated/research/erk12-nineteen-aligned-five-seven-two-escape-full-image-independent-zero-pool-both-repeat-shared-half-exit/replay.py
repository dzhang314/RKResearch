"""Exact both-repeat zero-pool shared-half-clock exclusion."""
import itertools
import math
import flint
C=flint.fmpq_mpoly_ctx.get(['t','z','w','X'])
t,z,w,X=C.gens()
CZ=flint.fmpz_mpoly_ctx.get(['t','z','w','X'])

def det(A):
    n=len(A); ans=C.constant(0)
    for perm in itertools.permutations(range(n)):
        sign=(-1)**sum(perm[i]>perm[j] for i in range(n) for j in range(i+1,n))
        term=C.constant(sign)
        for i,j in enumerate(perm): term*=A[i][j]
        ans+=term
    return ans

def coeff_x(p,j):
    return C.from_dict({(a,b,c,0):v for (a,b,c,k),v in p.to_dict().items() if k==j})

def primitive(p):
    data=p.to_dict(); den=math.lcm(*(int(v.q) for v in data.values()))
    ints={k:int(v.p)*(den//int(v.q)) for k,v in data.items()}
    g=math.gcd(*ints.values())
    return CZ.from_dict({k:v//g for k,v in ints.items()})

def Df(x):return 132*x**5-330*x**4+300*x**3-120*x**2+20*x-1
D=Df(X)
K=(42*X**2*(1-X)**2*D.derivative('X'))%D
HE=(X-t)*(X-2*t)*(X-t*z)*(X-(2*t-1))*(X-(1-(1-t)*w))
cols=[HE*X**j%D for j in range(4)]+[K]
F0=primitive(det([[coeff_x(p,i) for p in cols] for i in range(5)]))
assert F0.degrees()==(20,4,4,0) and len(F0.to_dict())==375
def repeat(a,b):
    q,r=divmod(16*Df(a*b)-b**3*(3*b**2-15*b+20)*Df(2*a),b-2)
    assert not r
    return primitive(q)
Rf=repeat(t,z);Rr=repeat(1-t,w)
assert Rf.degrees()==(5,4,0,0) and Rr.degrees()==(5,0,4,0)
A1=Rr.resultant(F0,'w')
assert A1.degrees()==(88,16,0,0) and len(A1.to_dict())==1241
A=Rf.resultant(A1,'z')
assert A.degrees()==(384,0,0,0)
Auni=flint.fmpz_poly([int(A.to_dict().get((i,0,0,0),0))for i in range(385)])
T=flint.fmpq_poly([0,1])
q,rem=divmod(flint.fmpq_poly(Auni),Df(2*T)**16*Df(2*(1-T))**16)
assert not rem and q.degree()==224
F=q.numer();g=math.gcd(*(int(c)for c in F.coeffs()))
F=flint.fmpz_poly([int(c)//g for c in F.coeffs()])
if F.leading_coefficient()<0:F=-F
assert F.degree()==224
print('exact Cauchy determinant degrees (20,4,4); nested resultants degrees (88,16), 384')
print('exact guarded factorization: D5(2t)^16 D5(2(1-t))^16 times primitive degree 224 (nonzero scalar)')

def fm(q,p):return flint.nmod_poly([int(c)%p for c in q.coeffs()],p)
def prime_divisors(n):
    ans=[];d=2
    while d*d<=n:
        if n%d==0:
            ans.append(d)
            while n%d==0:n//=d
        d+=1
    if n>1:ans.append(n)
    return ans

def irreducible_check(q,p):
    n=q.degree();x=flint.nmod_poly([0,1],p)%q
    targets={n//d for d in prime_divisors(n)}
    z=x
    for i in range(1,n+1):
        z=z.pow_mod(p,q)
        if i in targets:assert (z-x).gcd(q).degree()==0
    assert z==x

poss=set(range(225))
for pr,expected in [(19,[2,2,4,40,176]),(23,[2,26,196]),(31,[18,52,77,77])]:
    reduction=fm(F,pr);assert reduction.degree()==224
    unit,fac=reduction.factor()
    product=flint.nmod_poly([unit],pr)
    ds=[]
    for q,e in fac:
        assert e==1
        irreducible_check(q,pr)
        product*=q
        ds.append(q.degree())
    assert product==reduction and sorted(ds)==expected
    sums={0}
    for d in ds:sums|={k+d for k in sums}
    poss&=sums
    print('irreducible degree pattern',pr,sorted(ds),'common possible degrees',len(poss))
assert poss=={0,224}
print('degree 224 factor irreducible over Q')

pr=67;t0=59
def mp2u(p,var,args):
    coeff=[0]*(p.degrees()[var]+1)
    for k,v in p.to_dict().items():
        c=int(v)%pr
        for i,x0 in args.items():c=c*pow(x0,k[i],pr)%pr
        coeff[k[var]]=(coeff[k[var]]+c)%pr
    return flint.nmod_poly(coeff,pr)
def aslist(p):return [int(c)for c in p.coeffs()]
def inv(a):return pow(int(a),-1,pr)
def linroot(p):return -int(p[0])*inv(p[1])%pr
P=fm(F,pr);assert P.degree()==224 and P(t0)==0 and P.derivative()(t0)!=0
Rfz=mp2u(Rf,1,{0:t0});Rrw=mp2u(Rr,2,{0:t0})
assert Rfz.degree()==Rrw.degree()==4
assert aslist(Rfz)==[8,11,40,57,41] and aslist(Rrw)==[8,38,59,39,65]
gz=Rfz.gcd(mp2u(A1,1,{0:t0}));assert aslist(gz)==[30,1]
z0=linroot(gz)
gw=Rrw.gcd(mp2u(F0,2,{0:t0,1:z0}));assert aslist(gw)==[15,1]
w0=linroot(gw)
assert (t0,z0,w0)==(59,37,52)
u0=(1-t0)%pr;p=2*t0%pr;q=(2*t0-1)%pr;a=t0*z0%pr;b=(1-u0*w0)%pr
labels=[t0,p,a,q,b]
assert labels==[59,51,39,50,2] and len(set(labels))==5
assert t0 and u0 and z0 not in (0,1,2) and w0 not in (0,1,2)
x=flint.nmod_poly([0,1],pr);DD=Df(x)
assert DD.degree()==5 and DD.gcd(DD.derivative()).degree()==0
assert all(DD(y)!=0 for y in labels)
H=flint.nmod_poly([1],pr)
for y in labels:H*=x-y
g,ih,_=H.xgcd(DD);assert g.degree()==0
ih*=inv(g[0]);assert (H*ih)%DD==1
Z=(42*x**2*(1-x)**2*DD.derivative()*ih)%DD
assert Z.degree()==3
Hnew=Z*inv(Z[3])
assert aslist(Hnew)==[10,37,36,1]
assert Hnew.gcd(H*DD).degree()==0 and Hnew.gcd(Hnew.derivative()).degree()==0
print('good place p=67, t=59; unique gcd roots z=37, w=52; both quartic leaders units')
print('early distinct nonfixed labels',labels,'monic recovered Hnew',aslist(Hnew))

MC=flint.nmod_mpoly_ctx.get(['X','e'],pr);X,e=MC.gens()
D5=Df(X)
Qnew=X**2+(int(Hnew[2])+e)*X+(int(Hnew[1])+int(Hnew[2])*e+e**2)
L3=(X-t0)*Qnew
FP=(X-p)*(X-a)*L3;GP=(X-q)*(X-b)*L3
def evx(P,x0):
    return MC.from_dict({(0,j):sum(int(c)*pow(x0,i,pr)for (i,k),c in P.to_dict().items()if k==j)%pr for j in range(P.degrees()[1]+1)})
f=FP+evx(FP,0)*D5;g=GP-evx(GP,1)*D5
jf=MC.from_dict({(i+1,j):int(c)*inv(i+1)%pr for (i,j),c in f.to_dict().items()})
prod=g*jf
I=flint.nmod_poly([sum(int(c)*inv(i+1)for(i,k),c in prod.to_dict().items()if k==j)%pr for j in range(prod.degrees()[1]+1)],pr)
assert aslist(I)==[20,25,21,0,58]
assert Hnew.gcd(I).degree()==0 and int(Hnew.resultant(I))==18
print('silent diagonal polynomial',aslist(I),'resultant with Hnew = 18 mod 67')
print('both-repeat zero-pool shared-half-clock chart excluded')
