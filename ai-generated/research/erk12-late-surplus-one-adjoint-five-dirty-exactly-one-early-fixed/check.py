"""Exact subresultants, exceptional reconstruction, and one good place of the final field."""
from itertools import permutations
import sympy as s
from flint import nmod_poly as Mod
z,v,t=s.symbols("z v t")
P=1-3*z/t+(4/t-2)*z**2;B=(z-t)*z*(z-1)*(z-s.Rational(1,2))
W=z*(z-1)*(z-t)*P;H=s.integrate(B,z);IH=s.integrate(H,z);IW=s.integrate(W,z)
k0=s.factor(2*(2*t-1)*t*P.subs(z,v));k1=t*v*(v-1)*(t-1)
N,D=s.factor(z-IH/H).as_numer_denom()
assert s.cancel(D-120*H/z**2)==0
R=18*t**3*v-18*t**3-6*t**2*v**2-29*t**2*v+33*t**2+4*t*v**2+14*t*v-15*t+4*v**2-5*v
def homogeneous(f):
    return s.Poly(sum(c*N**i*D**(2-i) for (i,),c in s.Poly(f,v).terms()),t,z)
f=homogeneous(R)
g=homogeneous(s.cancel(60*(k0*IH-k1*IW)/z**2)).exquo(s.Poly(z,t,z))
assert f.degree_list()==(5,8) and g.degree_list()==(5,11)
ps=s.subresultants(f.as_expr(),g.as_expr(),t)
assert [s.degree(p,t) for p in ps]==[5,5,4,3,2,1,0]
res=s.Poly(ps[-1],z);assert res.degree()==84
qq=lambda a:s.Poly(a,z,domain=s.QQ)
factors={qq(f).monic():m for f,m in s.factor_list(res.as_expr())[1]}
known=[(z,13),(z-1,2),(20*z**2-36*z+15,1),
       (20*z**4-84*z**3+135*z**2-100*z+30,1),(40*z**4-144*z**3+195*z**2-120*z+30,1),
       (24*z**4-120*z**3+225*z**2-180*z+50,4),(48*z**5-324*z**4+890*z**3-1245*z**2+880*z-250,2)]
for q,m in known:assert factors.pop(qq(q).monic())==m
assert len(factors)==1
q33,m=next(iter(factors.items()))
assert q33.degree()==33 and m==1 and q33.is_irreducible and q33.count_roots(-s.oo,s.oo)==3
for idx in (3,4):assert qq(known[idx][0]).count_roots(-s.oo,s.oo)==0
lt=s.Poly(ps[-2],t)
def coeff(p,i,q):return qq(s.Poly(p,t).nth(i)).rem(q)
def evalK(f,T,q):
    return sum([((T**i).rem(q)*qq(c)).rem(q) for (i,),c in s.Poly(f,t).terms()],qq(0)).rem(q)
for idx in (2,6):
    q=qq(known[idx][0]).monic()
    a=coeff(lt,1,q); b=coeff(lt,0,q)
    T=(-b*a.invert(q)).rem(q)
    dd=evalK(D,T,q);vv=(evalK(N,T,q)*dd.invert(q)).rem(q)
    if idx==2:assert T.is_zero and vv.is_zero
    else:assert vv==qq(z)
q=qq(known[5][0]).monic()
assert coeff(lt,1,q).is_zero and coeff(lt,0,q).is_zero
a=coeff(ps[-3],2,q)
assert not a.is_zero
T=qq(5+12*z**2-14*z-16*z**3/5)
assert (coeff(ps[-3],1,q)+2*a*T).rem(q).is_zero
assert (coeff(ps[-3],0,q)-a*T*T).rem(q).is_zero
assert evalK(D,T,q).is_zero
print("Degree-84 exact first-fixed resultant: eight irreducible factors, with the exceptional quadratic subresultant double root giving a forbidden pole.")
print("Only the irreducible degree-33 field remains; its three real roots are candidates prior to the second fixed equation.")
p=10000019;assert s.isprime(p)
X=Mod([0,1],p)
qZ=q33.clear_denoms(convert=True)[1].primitive()[1]
Q=Mod([int(c)%p for c in qZ.all_coeffs()[::-1]],p)
assert Q.degree()==33 and Q.roots()==[(425645,1)]
y=425645
def iv(x):return pow(int(x)%p,-1,p)
def ev(e):return int(e.subs(z,y))%p
tt=-ev(lt.TC())*iv(ev(lt.LC()))%p
vv=ev(N.subs(t,tt))*iv(ev(D.subs(t,tt)))%p
assert (tt,vv)==(2086540,4924820) and len({0,1,y,tt,vv})==5
def I(F):return Mod([0]+[int(c)*iv(i+1) for i,c in enumerate(F.coeffs())],p)
P=1-3*iv(tt)*X+(4*iv(tt)-2)*X**2
B=(X-tt)*X*(X-1)*(X-iv(2));H=I(B);W=X*(X-1)*(X-tt)*P;T=(X-vv)*B
eta=vv*(vv-1)*(tt-1)*iv(2*(2*tt-1)*int(P(vv)))%p;G=H-eta*W
assert I(G)(y)==0==I(T)(y)
fixed=132*X**5-330*X**4+300*X**3-120*X**2+20*X-1
nodes=[1]+[int(a) for a,m in fixed.roots() if m==1]
assert 0 not in nodes and len(set(nodes))==6
for a,b in permutations(nodes,2):
    z2=y*b*iv(a)%p
    assert (int(I(G)(z2))*int(T(y))-int(I(T)(z2))*int(G(y)))%p!=0
print("At 10000019: Y=425645, t=2086540, v=4924820; both first primitives are zero, but the second-fixed cross product is nonzero on all 30 ordered pairs.")
print("Exactly one of the first three nonzero clean abscissae must be fixed in the multidirty original-stage chart. Unrestricted ERK12 remains 19–20.")
