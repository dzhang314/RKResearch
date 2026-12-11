#!/usr/bin/env python3
import flint
from math import factorial as fac, gcd, lcm, prod
from itertools import permutations


def require(ok, where):
    if not ok:
        raise SystemExit("FAIL: "+where)


C=flint.fmpz_mpoly_ctx.get(["s","t","z"]); s,t,z=C.gens()
I=C.constant
def conv(a,b):
    out=[I(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j]+=x*y
    return out
def J(a,n=1):
    dd=[prod(range(j+1,j+n+1)) for j in range(len(a))]
    require(all(not a[j] or 2520%d==0 for j,d in enumerate(dd)),"moment scale")
    return [I(0)]*n+[a[j]*(2520//d) for j,d in enumerate(dd)]
def det(A):
    m=len(A)
    return sum((-1)**sum(f[i]>f[j] for i in range(m) for j in range(i+1,m))*
               prod(A[i][j] for i,j in enumerate(f)) for f in permutations(range(m)))
def cof(A):
    return [(-1)**j*det([[a for i,a in enumerate(row) if i!=j] for row in A])
            for j in range(5)]
def prim(a):
    return a//gcd(*(int(c) for c in a.to_dict().values()))
def exact(a,b,where):
    q,d=divmod(a,b);require(not d,where);return q
DD=fac(12)
M=[[DD*fac(i)*fac(j)//fac(i+j+1) for j in range(7)] for i in range(1,6)]
require(all(DD*fac(i)*fac(j)%fac(i+j+1)==0 for i in range(1,6) for j in range(7)),
        "anchored moment denominators")
def moments(a):
    return [sum(v*M[i][j] for j,v in enumerate(a)) for i in range(5)]
f=[I(0),I(0),(2*s)**2,-4*s,I(1)]
g=conv(conv(conv([I(0),I(1)],[-t,I(1)]),[-2*t,I(1)]),[-t*z,I(1)])
def mat(a):
    return [moments(f0) for f0 in [J(a),[I(0)]+J(a),J(a,2)]]
ell=[t**(j-1)*exact(16*z**j-2**j*z**3*(3*z*z-15*z+20),z*(z-2),
                    "repeat hyperplane polynomial") for j in range(1,6)]
df=cof(mat(f)+[ell])
cont=df[0]
for row in df[1:]:
    cont=cont.gcd(row)
require(prim(cont)==s*s,"supported row cofactor content")
df=[exact(row,cont,"cofactor division") for row in df]
B0=[[M[i][j+1] for j in range(5)] for i in range(5)]
BC=[[M[i][j+2] for j in range(5)] for i in range(5)]
r0,rc=[[sum(df[i]*v[i][j] for i in range(5)) for j in range(5)] for v in [B0,BC]]
K=exact(prim(det(mat(g)+[r0,rc])),t*t,"repeat half guard")
require(K.degrees()==(6,14,9),"true supported determinant degrees")
print("actual supported determinant: cofactor content s^2, earned guard t^2, degrees (6,14,9)")

Q=flint.fmpq_mpoly_ctx.get(["s","t","z","X"])
sq,tq,zq,X=Q.gens(); p=2*sq
J3=X**7/210-p*X**6/60+p*p*X**5/60
expr=(1-X)*(X-1+tq)*(X-1+2*tq)*(X-1+tq*zq)*J3
hi={}
for (i,j,k,l),v in expr.to_dict().items():
    hi[i,j,k]=hi.get((i,j,k),flint.fmpq(0))+v/(l+1)
dl=lcm(*(int(v.q) for v in hi.values()))
H=prim(C.from_dict({m:int(v.p)*(dl//int(v.q)) for m,v in hi.items()}))
require(H.degrees()==(2,3,1),"actual three-step degrees")

d5=[-1,20,-120,300,-330,132]
xi=1-2*s
coef=[sum(d5[i]*xi**(i-j-1) for i in range(j+1,6)) for j in range(5)]
def J5(X):
    return X*sum(coef[j]*X**j for j in range(5))
E=exact(16*J5(t*z)-z**3*(3*z*z-15*z+20)*J5(2*t),t*z*(z-2),"real echo guards")
require(E.degrees()==(4,4,3),"actual echo degrees")
PE=prim(E.resultant(H,"z")); PK=prim(K.resultant(H,"z"))
require(PE.degrees()==(10,11,0) and PK.degrees()==(24,35,0),"full integer projection degrees")
print("fixed-host projections: formal repeat-half degrees 11 and 35")

x=flint.fmpz_poly([0,1]); D=flint.fmpz_poly(d5)
off=66*x**4-132*x**3+84*x*x-18*x+1
require(D==(2*x-1)*off,"fixed host fields")
pm=19; ctx=flint.fmpz_mod_poly_ctx(pm); fq=ctx(list(off))
require(fq.degree()==4 and fq.is_irreducible(),"irreducible quartic at 19")
print("fixed hosts: rational center and one quartic, irreducible mod 19")

p=491; xd=flint.nmod_poly([0,1],p)
dm=flint.nmod_poly(d5,p); om=flint.nmod_poly(list(off),p)
def specialize(A,s0):
    aa=[0]*(A.degrees()[1]+1)
    for (i,j,k),co in A.to_dict().items():
        require(k==0,"eliminated variable")
        aa[j]=(aa[j]+int(co)*pow(s0,i,p))%p
    return flint.nmod_poly(aa,p)
for x0,s0,off_center in [(45,469,True),(246,123,False)]:
    require((1-2*s0)%p==x0 and dm(x0)==0 and dm.derivative()(x0)!=0,
            "simple fixed-host place")
    require(bool(om(x0)==0)==off_center and (off_center or (2*x0-1)%p==0),
            "correct characteristic-zero component")
    a,b=specialize(PE,s0),specialize(PK,s0)
    require((a.degree(),b.degree())==(11,35) and a.gcd(b).degree()==0,
            "full-degree coprimality at the good place")
    print(x0,s0,a.degree(),b.degree(),"coprime")
print("complementary forward echo with no middle pair excluded")
