#!/usr/bin/env python3
"""Exact tests for a raw physical 16 in the guarded ERK12 live17 repeat."""
import sympy as s

p=1009
a,f,y=s.symbols("a f y")

D5=lambda x:132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
L6=lambda x:924*x**6-2772*x**5+3150*x**4-1680*x**3+420*x*x-42*x+1
N=(a-f)*D5(a)*D5(f)*L6(y)-(L6(f)*D5(a)*(a-y)+L6(a)*D5(f)*(y-f))*D5(y)
K=s.Poly(s.cancel(N/((a-f)*(y-a)*(y-f))),y,a,f).primitive()[1]
k0,k1,k2,k3,k4=[s.Poly(K.as_expr().coeff(y,i),f,a) for i in range(5)]
A=s.Poly(-20*a*a+29*a*f-12*f*f,f,a)
C=s.Poly(-a**3+22*a*a*f-30*a*f*f+12*f**3,f,a)
af=s.Poly(a*f,f,a); ax=s.Poly(a,f,a); fx=s.Poly(f,f,a)
B=2*af*A; nr=-2*C; ns=3*fx*A
X1=B*(-4*k3-7*ax*k4); X3=-4*(B*k1+(nr+ns)*k0)
wn=4*(ax*B*X1-ns*X3); qn=4*nr*X3-3*ax*B*X1
dd=4*ax*B*k4*(4*nr-3*ns)
H1=(k4*wn*qn-k0*dd**2).exquo(fx*A*k4).primitive()[1]
H2=(dd*(4*B**2*k2-3*ax**2*B**2*k4-4*nr*ns*k0)-k4*((4*B**2+3*ax*B*nr)*wn+10*B**2*qn)).exquo(af**2*A**2*k4).primitive()[1]
m2=(a-2*f)*(a*a+2*a*f-2*f*f);m3=a*f*(a*a-10*a*f+6*f*f);m4=-2*a*a*f*f*(7*a-4*f);m5=-10*a**3*f*f*(2*a-f);m6=-5*a**4*f*f*(5*a-2*f)
m1=20*m2-120*m3+300*m4-330*m5+132*m6; I=s.Poly(m2-f*m1,f,a);F0=s.Poly(-f*(5*a*a-6*a*f+2*f*f),f,a)
G=(F0*C+ax*I*A).primitive()[1]

assert (K.degree(y),K.degree(a),K.degree(f)) == (4,4,4)
assert [(V.degree(a),V.degree(f)) for V in (G,H1,H2)] == [(8,6),(22,17),(13,10)]

# One exact norm in Z[a]; its minimal a-power really is 36.
R2=s.Poly(s.resultant(G.as_expr(),H2.as_expr(),f),a)
assert R2.degree()==133 and R2.LC()%p==353
assert min(exponent for (exponent,),_ in R2.terms())==36
R2red=R2.exquo(s.Poly(a**36,a))
assert R2red.degree()==97 and R2red.eval(0)%p

def plus(u, v):
    r = [0]*max(len(u), len(v))
    for i, c in enumerate(u): r[i] = c
    for i, c in enumerate(v): r[i] = (r[i]+c) % p
    return r


def scale(u, factor):
    return [factor*c % p for c in u]


def mul(u, v):
    r = [0]*(len(u)+len(v)-1)
    for i, c in enumerate(u):
        for j, d in enumerate(v):
            r[i+j] += c*d
    return [c % p for c in r]


def ev(u, x):
    z = 0
    for c in reversed(u): z = (z*x+c) % p
    return z


def reconstruct(values):
    r, base = [0], [1]
    for x, b in enumerate(values):
        d = (b-ev(r, x))*pow(ev(base, x), -1, p) % p
        r = plus(r, scale(base, d))
        base = mul(base, [(-x) % p, 1])
    return s.Poly.from_list(r[::-1], a, modulus=p)



def coefficients(P):
    return [[int(P.coeff_monomial(f**i*a**j)) % p
             for j in range(P.degree(a)+1)] for i in range(P.degree(f)+1)]


gc,hc1,hc2=map(coefficients,(G,H1,H2))
def sample(rows,z,n):
    gg=[ev(row,z) for row in gc]
    hh=[ev(row,z) for row in rows]
    return sylvester_general(gg,hh,6,n)


def sylvester_general(u,v,m,n):
    A = ([[0]*i+u[::-1]+[0]*(n-1-i) for i in range(n)]
         + [[0]*i+v[::-1]+[0]*(m-1-i) for i in range(m)])
    det=1
    for i in range(m+n):
        h=next((j for j in range(i,m+n) if A[j][i] % p),None)
        if h is None: return 0
        if h!=i:
            A[h],A[i]=A[i],A[h]
            det=-det
        d=A[i][i] % p
        det=det*d % p
        inv=pow(d,-1,p)
        for j in range(i+1,m+n):
            r=A[j][i]*inv % p
            if r:
                for k in range(i+1,m+n):
                    A[j][k]=(A[j][k]-r*A[i][k]) % p
    return det % p


cap=6*22+17*8
R1=reconstruct([sample(hc1,z,17) for z in range(cap+1)])
assert R1.degree()==228
for z in (cap+1,cap+6,p-1):
    assert (int(R1.eval(z))-sample(hc1,z,17)) % p==0
    assert (int(R2.eval(z))-sample(hc2,z,10)) % p==0
assert s.gcd(R1,s.Poly(R2,a,modulus=p)) == s.Poly(a**36,a,modulus=p)
assert s.gcd(R1,s.Poly(R2red,a,modulus=p)).is_one
print("live17/raw16, two numerical pairs: modular degree 228, exact degree 133, exact a-valuation 36")

# When one root n/d of K_af is already measured, the remaining
# triple has a pair with (3*u-2*a)(3*t-2*a)=-a^2/2.
def root_and_triple(num,den,first_divisor):
    head=k4*num**4+k3*num**3*den+k2*num**2*den**2+k1*num*den**3+k0*den**4
    S3=-k3*den-k4*num
    L3=k2*den**2+k3*num*den+k4*num**2
    P3=-(k1*den**3+k2*num*den**2+k3*num**2*den+k4*num**3)
    sx=3*S3-6*ax*k4*den
    lx=9*L3-12*ax*den*S3+12*ax**2*k4*den**2
    px=27*P3-18*ax*den*L3+12*ax**2*den**2*S3-8*ax**3*k4*den**3
    J=8*px**2+4*ax**2*sx*px*den**2+2*ax**4*k4*lx*den**4+ax**6*k4**2*den**6
    return head.exquo(first_divisor).primitive()[1],J.primitive()[1]


def check_single(label,num,den,divisor,bidegrees,shape):
    H,J=root_and_triple(num,den,divisor)
    assert [(P.degree(a),P.degree(f)) for P in (H,J)]==bidegrees
    degree,valuation,leader,mod_degree=shape
    R=s.Poly(s.resultant(G.as_expr(),H.as_expr(),f),a)
    assert R.degree()==degree and R.LC()%p==leader
    assert min(j for (j,),_ in R.terms())==valuation
    reduced=R.exquo(s.Poly(a**valuation,a))
    assert reduced.degree()==degree-valuation and reduced.eval(0)%p
    hc,jc=map(coefficients,(H,J))
    n=J.degree(f); cap=6*J.degree(a)+n*8
    assert cap+6 < p-1
    N=reconstruct([sample(jc,z,n) for z in range(cap+1)])
    assert N.degree()==mod_degree
    for z in (cap+1,cap+6,p-1):
        assert (int(N.eval(z))-sample(jc,z,n))%p==0
        assert (int(R.eval(z))-sample(hc,z,H.degree(f)))%p==0
    assert s.gcd(N,s.Poly(R,a,modulus=p))==s.Poly(a**valuation,a,modulus=p)
    assert s.gcd(N,s.Poly(reduced,a,modulus=p)).is_one
    print(label, ": exact degree",degree,"a-valuation",valuation,"modular degree",mod_degree)


# Raw11/living12, with the offpole raw label at the literal origin.
one=s.Poly(1,f,a)
check_single("origin mate",B*(ax-1),B-nr,one,[(20,16),(32,26)],(200,72,515,352))

# Living11/raw12, with an actual E6 indicator estimating the tap.
Q0_scaled=y*(6*y*y-15*a*y+10*a*a)  # 120 times M(y)/y in the common tap
qa=s.Poly(Q0_scaled.subs(y,a),f,a)
qf=s.Poly(Q0_scaled.subs(y,f),f,a)
assert qa.as_expr()==a**3
ka=s.Poly(K.as_expr().subs(y,a),f,a)
kf=s.Poly(K.as_expr().subs(y,f),f,a)
den=(qa*kf-qf*ka).exquo(fx-ax)
num=(ax*qa*kf-fx*qf*ka).exquo(fx-ax)
check_single("living11 indicator",num,den,ka*kf,[(28,20),(68,50)],(308,48,167,760))
