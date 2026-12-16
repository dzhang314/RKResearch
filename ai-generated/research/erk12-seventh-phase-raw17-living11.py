#!/usr/bin/env python3
"""Exact modular norms for the guarded raw17/living11 ERK12 subcase."""
import sympy as s

p = 1009
a, x, f = s.symbols("a x f")


def D5(x):
    return 132*x**5-330*x**4+300*x**3-120*x**2+20*x-1


def L6(x):
    return 924*x**6-2772*x**5+3150*x**4-1680*x**3+420*x**2-42*x+1


t = a/2
pencil = ((a-t)*D5(a)*D5(t)*L6(x)
          -(L6(t)*D5(a)*(a-x)+L6(a)*D5(t)*(x-t))*D5(x))
K = s.Poly(s.cancel(pencil/(a*(x-a)*(x-t))), x, a).primitive()[1]
assert K.degree(x) == 4 and K.degree(a) == 8
assert all(v.is_Integer for v in K.coeffs())
ks = [s.Poly(K.as_expr().expand().coeff(x,i), a).all_coeffs()[::-1]
      for i in range(5)]
k0,k1,k2,k3,k4 = [K.as_expr().expand().coeff(x,i) for i in range(5)]

# Common a^2 removed from the r0-model moments.
m2 = (a-2*f)*(a*a+2*a*f-2*f*f)
m3 = a*f*(a*a-10*a*f+6*f*f)
m4 = -2*a*a*f*f*(7*a-4*f)
m5 = -10*a**3*f*f*(2*a-f)
m6 = -5*a**4*f*f*(5*a-2*f)
m1 = 20*m2-120*m3+300*m4-330*m5+132*m6
I = s.expand(m2-f*m1)
F = s.expand((m3-f*m2)/2)
B = 2*a*a*(f-a/2)*f
D = s.expand(F*(6*f*f-9*a*f-a*a)+a*f*(11*a-6*f)*I)
Wn, Sn = s.expand(B*F), s.expand(a*D+B*I)
Gn = s.expand(-(f*k4+k3)*D-k4*Sn)
exprs = [s.Poly(f*Gn*Wn-k0*D**2,a,f),
         s.Poly(k4*Wn*D+Gn*Sn-(k2+f*k3+f*f*k4)*D**2,a,f)]
d6,d5 = D.coeff(f,6),D.coeff(f,5)
w6,w5,s6 = Wn.coeff(f,6),Wn.coeff(f,5),Sn.coeff(f,6)
lambdas = [-d6*w6,-d6*d6]
mus = [-d6*w5-d5*w6-s6*w6,-d6*(s6+2*d5)]
kf = K.as_expr().subs(x,f)
for expr,ll,mm,cap in zip(exprs,lambdas,mus,[22,24]):
    assert expr.degree(a) <= cap and expr.degree(f) == 14
    assert min(m[1] for m,_ in expr.terms()) >= 2
    reduced = s.Poly(s.cancel(expr.as_expr()/f**2)-(ll*f**8+mm*f**7)*kf,a,f)
    assert reduced.degree(f) <= 10 and all(v.is_Integer for v in reduced.coeffs())


# Arithmetic in F_p[f], coefficients in increasing order.
def tr(c):
    while c and not c[-1]:
        c.pop()
    return c


def plus(u,v):
    r=[0]*max(len(u),len(v))
    for i,c in enumerate(u): r[i]=c
    for i,c in enumerate(v): r[i]=(r[i]+c)%p
    return tr(r)


def scale(u,h):
    return tr([c*h%p for c in u])


def mul(u,v):
    if not u or not v: return []
    r=[0]*(len(u)+len(v)-1)
    for i,c in enumerate(u):
        for j,d in enumerate(v): r[i+j]+=c*d
    return tr([c%p for c in r])


def ev(u,b):
    out=0
    for c in reversed(u): out=(out*b+int(c))%p
    return out


def rem(u,v):
    c=list(u)
    z=pow(v[-1],-1,p)
    while len(c)>=len(v):
        q=c[-1]*z%p
        j=len(c)-len(v)
        for i,b in enumerate(v): c[i+j]=(c[i+j]-q*b)%p
        tr(c)
    return c


def norm(u,v,m,n):
    """Evaluate the formal degree-(m,n) Sylvester determinant."""
    if not u or not v: return 0
    dm,dn=len(u)-1,len(v)-1
    if dm<m and dn<n: return 0  # both leading forms vanish at infinity
    k=pow(v[-1],m-dm,p)*pow(u[-1],n-dn,p)%p
    if (m-dm)*n%2: k=-k
    while True:
        m,n=len(u)-1,len(v)-1
        if n==0: return k*pow(v[0],m,p)%p
        r=rem(u,v)
        if not r: return 0
        k=k*pow(v[-1],m-len(r)+1,p)%p
        if m*n%2: k=-k
        u,v=v,r


def sylvester(u,v,m,n):
    """Independent small determinant for spot checks, including drops."""
    pu=[0]*(m+1-len(u))+list(reversed(u))
    pv=[0]*(n+1-len(v))+list(reversed(v))
    A=([[0]*i+pu+[0]*(n-1-i) for i in range(n)]
       +[[0]*i+pv+[0]*(m-1-i) for i in range(m)])
    d=1
    for j in range(m+n):
        k=next((i for i in range(j,m+n) if A[i][j]%p),None)
        if k is None:return 0
        if k!=j:A[j],A[k]=A[k],A[j];d=-d
        c=A[j][j]%p
        d=d*c%p
        z=pow(c,-1,p)
        for i in range(j+1,m+n):
            q=A[i][j]*z%p
            for l in range(j,m+n): A[i][l]=(A[i][l]-q*A[j][l])%p
    return d%p


def interpolate(vals):
    """Forward Newton differences at 0,1,...,degree bound."""
    out,b,k=[],[1],0
    while vals:
        out=plus(out,scale(b,vals[0]))
        vals=[(vals[j+1]-vals[j])%p for j in range(len(vals)-1)]
        if vals: b=scale(mul(b,[-k%p,1]),pow(k+1,-1,p))
        k+=1
    return out


def row(a0):
    kk=tr([ev(c,a0) for c in ks])
    k0,k1,k2,k3,k4=(kk+[0]*5)[:5]
    m2=mul([a0,-2],[a0*a0%p,2*a0%p,-2%p])
    m3=scale([0,a0*a0%p,-10*a0%p,6],a0)
    m4=scale([0,0,7*a0%p,-4%p],-2*a0*a0)
    m5=scale([0,0,2*a0%p,-1%p],-10*a0**3)
    m6=scale([0,0,5*a0%p,-2%p],-5*a0**4)
    m1=[]
    for b,v in zip([20,-120,300,-330,132],[m2,m3,m4,m5,m6]):
        m1=plus(m1,scale(v,b))
    ii=plus(m2,[0]+scale(m1,-1))
    ff=scale(plus(m3,[0]+scale(m2,-1)),pow(2,-1,p))
    bb=scale([0,-a0%p,2],a0*a0)
    dd=plus(mul(ff,[-a0*a0%p,-9*a0%p,6]),
            mul(ii,[0,11*a0*a0%p,-6*a0%p]))
    sn=plus(scale(dd,a0),mul(bb,ii))
    wn=mul(bb,ff)
    gn=scale(plus(mul([k3,k4],dd),scale(sn,k4)),-1)
    d2=mul(dd,dd)
    g1=plus([0]+mul(gn,wn),scale(d2,-k0))
    g2=plus(plus(scale(mul(wn,dd),k4),mul(gn,sn)),
            scale(mul([k2,k3,k4],d2),-1))
    return kk,g1,g2


vals1,vals2=[],[]
for a0 in range(209):
    u,v,w=row(a0)
    if a0<=200: vals1.append(norm(u,v,4,14))
    vals2.append(norm(u,w,4,14))
    if a0 in (0,1,17,197) or len(u)<5 or len(v)<15 or len(w)<15:
        assert norm(u,v,4,14)==sylvester(u,v,4,14)
        assert norm(u,w,4,14)==sylvester(u,w,4,14)
r1=interpolate(vals1)
r2=interpolate(vals2)
assert len(r1)==201 and len(r2)==209
for a0 in range(500,507):
    u,v,w=row(a0)
    assert ev(r1,a0)==norm(u,v,4,14)
    assert ev(r2,a0)==norm(u,w,4,14)

v,w=r1,r2
while w: v,w=w,rem(v,w)
gcd=scale(v,pow(v[-1],-1,p))
same=mul(mul(ks[0],ks[0]),mul(ks[4],ks[4]))
same=scale(same,pow(int(same[-1]),-1,p))
assert gcd==same and len(gcd)==33
assert len(ks[0])==len(ks[4])==9 and int(ks[0][-1])%p and int(ks[4][-1])%p
print("exact norm degree bounds attained: 200,208; modular gcd exactly k0^2 k4^2")

# Complementary living-12 case, reusing the preceding exact frame and data.
S2, W2 = s.symbols("S2 W2")
m = [None, m1, m2, m3, m4, m5, m6]
M = x**2*(6*x*x-15*a*x+10*a*a)/120
assert s.expand(sum(c*m[i+1] for (i,), c in s.Poly(M, x).terms())
                - a**4*f*(a-f)/12) == 0
K3 = (x-t)*(x*x-S2*x+W2)
H4 = (x-a)*K3
J4 = sum(c*m[i+2]/(i+2) for (i,), c in s.Poly(H4, x).terms())
A = -20*a*a+29*a*f-12*f*f
C = -a**3+22*a*a*f-30*a*f*f+12*f**3
assert s.expand(J4 + a**4*(K3.subs(x, f)-K3.subs(x, a)
                *f*(6*f*f-15*a*f+10*a*a)/a**3)/3
                + a*a*(a*f*A*(S2-a)+C*W2)/12) == 0
G = s.Poly(s.cancel((F*C+a*f*I*A)/f), f, a)
assert G.degree(a) == 8 and G.degree(f) == 6
assert all(c.is_Integer for c in G.coeffs())


def columns(P):
    return [[int(P.coeff_monomial(f**i*a**j)) % p
             for j in range(P.degree(a)+1)] for i in range(P.degree(f)+1)]


Fp, Ip = s.Poly(F, f, a), s.Poly(I, f, a)
assert (Fp.degree(a), Fp.degree(f), Ip.degree(a), Ip.degree(f)) == (2, 4, 5, 4)
fc, ic, gc = map(columns, (Fp, Ip, G))


def sample_living12(a0, n):
    kk = [ev(c, a0) for c in ks]
    if n == 6:
        return sylvester(tr(kk), tr([ev(c, a0) for c in gc]), 4, 6)
    _, k1, k2, k3, k4 = kk
    ff, ii = [ev(c, a0) for c in fc], [ev(c, a0) for c in ic]
    ee = plus(scale(ii, a0), scale(ff, -1))
    sn = [(-k3-a0*k4) % p, (-k4) % p]  # S_n - a k_4
    tn, pn = [k2,k3,k4], scale([k1,k2,k3,k4], -1)
    dn = plus(plus(scale(mul(sn, ff), a0), mul(ii, pn)), scale(mul(tn, ff), -1))
    bb = plus(plus(scale(mul(mul(ff, ee), mul(ee, pn)), k4),
                   scale(mul(mul(sn, ff), mul(ee, dn)), -1)),
              mul(ii, mul(dn, dn)))
    assert len(bb) <= 19
    return sylvester(tr(kk), bb, 4, 18)


# B_* has deg_a <= max(30,30,31), deg_f <= max(15,16,18).
bounds = (4*8+6*8, 4*31+18*8)
R, T = [interpolate([sample_living12(z, n) for z in range(d+1)])
        for n,d in zip((6,18),bounds)]
assert (len(R)-1,len(T)-1) == bounds
for n,d,norm_poly in zip((6,18), bounds, (R,T)):
    for z in (d+1,d+6,p-1):
        assert ev(norm_poly,z) == sample_living12(z,n)
while T: R,T = T,rem(R,T)
assert len(R) == 1
print("guarded raw17 / living12:", bounds, "mod 1009 gcd 1")
