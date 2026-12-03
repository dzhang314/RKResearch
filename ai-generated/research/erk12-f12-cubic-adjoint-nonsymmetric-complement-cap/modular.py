"""Exact degree-six residue field, Gauss-forced original forms, all physical chronologies."""
from itertools import permutations, combinations
from collections import Counter
from hashlib import sha256
from math import isqrt
from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx
from model import regular, singular, mul

p=181
assert all(p%d for d in range(2,isqrt(p)+1))
assert all(v%p for v in (2,3,4,5,6,7,8,9,10,11,132))
R=fmpz_mod_poly_ctx(p)
X=R.gen()
V=R([2,169,163,177,0,0,1])
def exp(a,n):
    w=R.one()
    while n:
        if n&1:w=(w*a)%V
        a=(a*a)%V
        n//=2
    return w
assert exp(X,p**6)==X
assert all((exp(X,p**d)-X).gcd(V)==R.one()for d in (2,3))
print("prime 181; explicit irreducible field modulus x^6+177x^3+163x^2+169x+2")
F=fq_default_ctx(modulus=V)
K=fq_default_poly_ctx(F)
z=K.gen()
bank=[52,81,91,101,130]
A=[F(u)for u in bank]
one=F(1);zero=F(0)
def rootkey(u):return tuple(int(v)for v in u.to_list())
def nodal(roots):
    p0=K.one()
    for r in roots:p0*=z-r
    return p0
assert 132*nodal(A)==132*z**5-330*z**4+300*z**3-120*z*z+20*z-1
assert len(set(bank))==5 and all(u not in (0,1)for u in bank)
print("all five distinct nonendpoint Gauss residues",*bank)
c=Counter()
for i,j in combinations(range(5),2):
    a,b=A[i],A[j]
    if a+b==one:continue
    _,d,b0,b1=regular(a,b)
    assert d!=0 and b1==0 and b0!=0,(i,j,d,b0,b1)
    c["reg"]+=1
    print("regular pair",bank[i],bank[j],"primitive pivot",int(d.to_list()[0]),
          "constant fourth gate",int(b0.to_list()[0]))
E0=12*z**2-45*z+40;rows=[]
for i,j in permutations(range(5),2):
    h,b=A[i],A[j]
    if h+b==one:continue
    S,d,g=singular(h,b)
    assert d!=0 and g!=0,(i,j,d,g)
    rr=K(S).roots()
    assert len(rr)==3 and all(k==1 for _,k in rr)
    rr=sorted([v for v,_ in rr],key=rootkey)
    assert nodal(rr)==K(S)
    assert len(set(map(rootkey,[zero,one,h,b,*rr])))==7
    c["last"]+=1
    count=Counter()
    for rho,u,x,y in permutations((b,*rr)):
        if y==b:continue
        s=u/rho;m=b/rho
        W=[m**(k+4)/(k+4)-(1+s)*m**(k+3)/(k+3)+s*m**(k+2)/(k+2)for k in range(3)]
        g0=-3*z**2*(z-2)*K([-600*s+8400,-3300*s-21850,10475*s+22470,-11160*s-11430,
                             5715*s+2880,-1440*s-288,144*s])/2
        g1=-3*z*(z-2)*E0*K([200,-105*s-305,155*s+150,-75*s-24,12*s])
        g2=-E0*E0*K([-60,30*s+55,-27*s-12,6*s])
        f0,f1=g1*W[0]-g0*W[1],g2*W[0]-g0*W[2]
        assert f0.degree()==9 and f1.degree()==9 and f0.gcd(f1)==K.one(),(i,j,rho,u,x,y)
        count[(rho,u,x).index(b)]+=1
        c["earlier"]+=1
    assert count=={0:6,1:6,2:6}
    rows.append((bank[i],bank[j],tuple(rootkey(r)for r in rr)))
    print("singular pair",bank[i],bank[j],"primitive/bush pivot",int(d.to_list()[0]),
          "last gate",int(g.to_list()[0]),"18 earlier orders degree 9/9, gcd 1")
assert c=={"reg":8,"last":16,"earlier":288}
print("all cubic roots in prescribed degree-six field; root tuple SHA256",sha256(repr(rows).encode()).hexdigest())
print("8 regular choices, 16 last-contact closures, and all 288 earlier-contact chronologies")
