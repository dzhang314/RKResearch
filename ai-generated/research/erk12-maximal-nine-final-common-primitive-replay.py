"""Exact common primitive/rank replay for the two last measured maximal-nine ERK12 continuations."""
import sympy as S

z,t,r=S.symbols('z t r')
D5=lambda x:132*x**5-330*x**4+300*x**3-120*x**2+20*x-1
F=lambda x,v:1-(v+2)*x+(v+2)*(v+3)*x*x/4-(v+2)*(v+3)*(v+4)*x**3/60
P=2*F(z,t)+z*S.diff(F(z,t),z)
cols=[z*F(z,t),z*z*F(z,t),P,z*P,z*z*P]
model=S.Matrix([[S.Poly(v,z).nth(i) for v in cols] for i in range(6)])
rhs=S.Matrix([S.Poly(D5(r*z),z).nth(i) for i in range(6)])
A=model[:5,:]
det=lambda M:M.det(method='domain-ge')
assert S.expand(det(A)+(t-1)*(t+2)**2*(t+3)/10)==0
d=[]
for i in range(5):
    M=A.copy()
    M[:,i]=rhs[:5,:]
    d.append(det(M))
q=z*(z-1)*(d[0]+z*d[1])-(2+(t-6)*z)*(d[2]+z*d[3]+z*z*d[4])

def pp(f,*gens):
    return S.Poly(f,*gens,domain=S.QQ).clear_denoms()[1].primitive()[1]

N=pp(S.Poly(det(model.row_join(rhs)),r,t,domain=S.QQ)
     .exquo(S.Poly((t-1)*(t+2)**2*(t+3),r,t,domain=S.QQ)),r,t)
Q=pp(S.Poly(q,z,r,t,domain=S.QQ)
     .exquo(S.Poly((t-1)*(t+2),z,r,t,domain=S.QQ)),z,r,t)
G=pp(S.resultant(F(z,t),Q.as_expr(),z),r,t)
assert (N.degree_list(),Q.degree_list(),G.degree_list())==((5,5),(3,4,5),(12,15))
assert S.Poly(N.as_expr(),r).LC().is_Integer
R0=pp(S.resultant(N.as_expr(),G.as_expr(),r),t)
assert R0.degree()==75
R=pp(R0.exquo(S.Poly((t+2)**15*(t+3)**14,t)),t)
assert R.degree()==46

def powmod(b,n,m):
    y=S.Poly(1,m.gens[0],modulus=m.get_modulus())
    while n:
        if n&1:
            y=(y*b).rem(m)
        b=(b*b).rem(m)
        n//=2
    return y

# A single irreducible, degree-preserving reduction of the characteristic-zero residual.
rp=R.set_modulus(233)
assert rp.degree()==46
rp=rp.monic()
v=S.Poly(t,t,modulus=233)
w=v
for i in range(1,47):
    w=powmod(w,233,rp)
    if i in (2,23):
        assert rp.gcd(w-v).degree()==0
assert w==v

p0=17
RP=R.set_modulus(p0)
assert RP.degree()==46 and RP.eval(2)==0 and RP.diff().eval(2)!=0
nr=N.as_expr().subs(t,2)
gr=G.as_expr().subs(t,2)
n17=S.Poly(nr,r,modulus=p0)
g17=S.Poly(gr,r,modulus=p0)
assert n17.degree()==5 and n17.gcd(g17).monic()==S.Poly(r-9,r,modulus=p0)
f17=pp(F(z,2),z).set_modulus(p0)
q17=Q.as_expr().subs({t:2,r:9})
assert f17.degree()==3 and f17.gcd(S.Poly(q17,z,modulus=p0)).monic()==S.Poly(z-9,z,modulus=p0)

# Numerical-zero raw8 is a separate exact binomial, not a reduction at r=0.
f0=z*z-120*z**5
R0L=S.Rational(63,2)-S.Rational(2989,15)*z
R0M=-S.Rational(1,2)-S.Rational(23,4)*z+S.Rational(1189,30)*z*z
assert S.expand(z*D5(z)-R0L*f0-R0M*S.diff(f0,z))==0
assert S.expand(z*R0L+8*R0M)==S.Rational(589,5)*z*z-S.Rational(29,2)*z-4
assert S.gcd(S.Poly(120*z**3-1,z),S.Poly(1178*z*z-145*z-40,z)).degree()==0

X,p,b,y=S.symbols('X p b y')
Y=1-X
a=9*9%p0
f=X*X*F(X/9,2)
J=lambda u:S.Poly(u,X).integrate().as_expr()
integral=lambda u:J(u).subs(X,1)
W=Y**2*(Y-p)**2/4
B=Y**3*(6*Y**2-15*p*Y+10*p*p)/120
C=Y**4*(2*Y**2-6*p*Y+5*p*p)/240
assert S.expand(-S.diff(B,X)-W)==S.expand(-S.diff(C,X)-B)==0
Rxy=(X-a)*(X-b)
h=(X-a)*f-J(f)

def fp(U):
    return S.Poly({m:int(c.numerator)*pow(int(c.denominator)%p0,-1,p0)%p0
                   for m,c in S.Poly(U,p,domain=S.QQ).terms()},p,modulus=p0)

def pair(U,variable,ix,jx):
    rows=[]
    for w in U:
        g=S.Poly(integral(w),variable)
        assert g.degree()<=1
        rows.append([fp(g.nth(i)) for i in range(2)])
    def minor(ij):
        i,j=ij
        return rows[i][0]*rows[j][1]-rows[i][1]*rows[j][0]
    x,z=minor(ix),minor(jx)
    assert x.degree()==4 and x.gcd(z).degree()==0
    return x.degree(),z.degree(),x.gcd(z).degree()

raw=[f*w for w in (Rxy*W,(2*X-a-b)*B,(X-a)*B-C,
                    -S.diff(W*Rxy,X),-S.diff(Y*W*Rxy,X))]
live=[Y**(i+1)*(Y-y)*(Y-p)*h for i in range(3)]
live += [((Y-y)*W-B)*h,((Y-y)*B-2*C)*f]
ar=pair(raw,b,(0,1),(0,2))
al=pair(live,y,(3,4),(0,1))
assert (ar,al)==((4,4,0),(4,2,0))
print('early',R.degree(),233,17,(2,9,9,13))
print('numerical-zero raw8',0)
print('late 17',ar,al)
