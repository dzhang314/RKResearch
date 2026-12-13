#!/usr/bin/env python3
"""One held exact check of the guarded L=0 branch, and no other branch."""
from fractions import Fraction as Q
from math import comb
import json

from sympy import Poly, QQ, Rational, Symbol

CAP_A = 21
CAP_B = 2


def need(ok, tag):
    if not ok:
        raise ArithmeticError(tag)


def trim(v):
    r = list(v)
    while r and not r[-1]:
        r.pop()
    return tuple(r)


def coeff(a, i):
    return a[i] if 0 <= i < len(a) else 0


def pad(v, n):
    need(len(v) <= n, "padded coefficient cap")
    return tuple(coeff(v,i) for i in range(n))


def add(a,b):
    return trim(coeff(a,i)+coeff(b,i) for i in range(max(len(a),len(b))))


def scale(a,k):
    return trim(x*k for x in a)


def sub(a,b):
    return add(a,scale(b,-1))


def mul(a,b):
    if not a or not b:
        return ()
    out = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j] = out[i+j]+x*y
    return trim(out)


def product(*factors):
    r = (Q(1),)
    for f in factors:
        r = mul(r,f)
    return r


def power(a,n):
    need(n >= 0,"nonnegative power")
    return product(*(a for _ in range(n)))


def div_coeff(a,b):
    if isinstance(a,(int,Q)) and isinstance(b,(int,Q)):
        return Q(a)/Q(b)
    return a/b


def divmod_poly(a,b):
    need(bool(b),"nonzero divisor")
    if len(a)<len(b):
        return (),a
    q = [0]*(len(a)-len(b)+1)
    r = list(a)
    inv = div_coeff(1,b[-1])
    while len(r)>=len(b):
        i = len(r)-len(b)
        k = r[-1]*inv
        q[i] = k
        for j,y in enumerate(b):
            r[i+j] = r[i+j]-k*y
        while r and not r[-1]:
            r.pop()
    return trim(q),tuple(r)


def rem(a,b):
    return divmod_poly(a,b)[1]


def exact(a,b,tag):
    q,r = divmod_poly(a,b)
    need(not r and mul(q,b)==a,tag+" quotient multiply-back")
    return q


def gcd_checked(a,b,tag):
    r,t = a,b
    u,v,x,y=(Q(1),),(),(),(Q(1),)
    while t:
        q,s = divmod_poly(r,t)
        need(add(mul(q,t),s)==r,tag+" division identity")
        r,t,u,x,v,y = t,s,x,sub(u,mul(q,x)),y,sub(v,mul(q,y))
    if r:
        inv = div_coeff(1,r[-1])
        r,u,v = scale(r,inv),scale(u,inv),scale(v,inv)
        exact(a,r,tag+" left")
        exact(b,r,tag+" right")
    need(add(mul(u,a),mul(v,b))==r,tag+" Bezout identity")
    return r,u,v


def legendre(n):
    return tuple(Q((-1)**(n-j)*comb(n,j)*comb(n+j,j))
                 for j in range(n+1))


A = (Q(0),Q(1))
L6,L7 = legendre(6),legendre(7)
H = exact(add(L6,L7),A,"Legendre H")
need(H==(14,-336,2520,-8400,13860,-11088,3432),"literal H")
AL,BE,GA = (scale(power(A,d),c)
            for d,c in ((1,Q(-6,5)),(2,Q(-6,5)),(3,Q(-8,7))))


def kernel_coefficients():
    # Numerator in X; each stored coefficient is a polynomial in a.
    num = [sub(scale(L7,coeff(H,i)),scale(H,coeff(L7,i))) for i in range(8)]
    k = [()] * 7
    k[6] = num[7]
    for i in range(6,0,-1):
        k[i-1] = add(num[i],mul(A,k[i]))
    def at(i):
        return k[i] if 0<=i<=6 else ()
    need(all(sub(at(i-1),mul(A,at(i)))==num[i] for i in range(8)),
         "kernel quotient all coefficients")
    need(all(len(p)<=7 for p in k) and k[6]==scale(H,-L7[-1]),
         "kernel bounds and leader")
    need(tuple(coeff(k[i],0) for i in (6,5,4,3))
         ==(-48048,164736,-221760,147840),"a=0 reference coefficients")
    return k


def exceptional_poly(k):
    k6,k5,k4,k3 = k[6],k[5],k[4],k[3]
    z = add(k5,mul(AL,k6))
    bracket = sub(add(scale(mul(k6,k4),4),power(mul(AL,k6),2)),power(k5,2))
    E = sub(sub(scale(product(k6,k6,sub(k3,mul(GA,k6))),8),
                scale(product(k6,k6,BE,z),4)),mul(z,bracket))
    need(bool(E) and len(E)-1<=CAP_A,"exceptional degree cap")
    need(coeff(E,0)==8*coeff(k6,0)**3*Q(-904,4459)!=0,"exceptional nonidentity")
    return E


def exact_factors(E):
    a=Symbol("a")
    p=Poly.from_list([Rational(c.numerator,c.denominator)
                       for c in reversed(E)],a,domain=QQ)

    def as_q(q):
        n,d = Rational(q).as_numer_denom()
        return Q(int(n),int(d))

    content, ff = p.factor_list()
    factors = []
    check = (as_q(content),)
    degree = 0
    for factor,m in ff:
        f = tuple(as_q(c) for c in reversed(factor.all_coeffs()))
        need(factor.is_irreducible and 0<len(f)-1<=CAP_A and m>0,
             "exact irreducible factor and exponent")
        degree += (len(f)-1)*m
        need(degree<=CAP_A,"factor degree budget")
        check = mul(check,power(f,m))
        factors.append((f,int(m),scale(f,1/f[-1])))
    need(check==E and degree==len(E)-1,"factor-list multiply-back and degree")
    return as_q(content),factors


def field(f):
    """Elements of Q[a]/(f), with reduced ascending coefficients."""
    class K:
        def __init__(self,x=0):
            if isinstance(x,K):
                self.p = x.p
            else:
                r = trim(Q(c) for c in x) if isinstance(x,(tuple,list)) else trim((Q(x),))
                self.p = rem(r,f)

        def __bool__(self):
            return bool(self.p)

        def __eq__(self,y):
            return self.p==K(y).p

        def __add__(self,y):
            return K(add(self.p,K(y).p))

        __radd__=__add__

        def __neg__(self):
            return K(scale(self.p,-1))

        def __sub__(self,y):
            return self+(-K(y))

        def __rsub__(self,y):
            return K(y)+(-self)

        def __mul__(self,y):
            return K(mul(self.p,K(y).p))

        __rmul__=__mul__

        def inv(self):
            g,u,_ = gcd_checked(self.p,f,"factor-field inverse")
            need(g==(Q(1),),"unit in exact factor field")
            v=K(u)
            need(self*v==1,"reduced inverse multiply-back")
            return v

        def __truediv__(self,y):
            return self*K(y).inv()

        def __rtruediv__(self,y):
            return K(y)*self.inv()

        def __pow__(self,n):
            need(n>=0,"nonnegative field exponent")
            r = K(1)
            for _ in range(n):
                r = r*self
            return r
    return K


def export_poly(p,K=None):
    if K is None:
        return [str(c) for c in p]
    return [[str(v) for v in K(c).p] for c in p]


def one_factor(k,E,f,m,monic):
    ans=dict(factor_ascending=export_poly(f),multiplicity=m)
    # An entire factor can be excluded before taking a field inverse,
    # but never from a sign or a reduction.
    a_guards={}
    for tag,g in (("a",A),("H(a)",H),("L7(a)",L7)):
        if not rem(g,monic):
            a_guards[tag]=export_poly(exact(g,monic,"exact a guard "+tag))
    if a_guards:
        return dict(ans,status="EXCLUDED_A_GUARD",exact_divisors=a_guards)

    K=field(monic)
    a=K(A)
    need(a and K(H) and K(L7) and K(E)==0,"paid factor-field guards")
    k=[K(q) for q in k]
    k6,k5,k4,k3=k[6],k[5],k[4],k[3]
    need(k6 and k6==-L7[-1]*K(H),"nonzero leading coefficient")
    al,be,ga=K(AL),K(BE),K(GA)
    al0,be0,ga0=Q(3,10)*a**2,Q(2,5)*a**3,Q(3,7)*a**4
    S=(al*k6-k5)/(2*k6)
    p3=k5+S*k6
    P2=k4+S*k5+S**2*k6
    need(k5+(2*S-al)*k6==0 and k3-(al-S)*P2-be*p3-ga*k6==0,
         "both L=0 and N=0 exact")

    # Ascending B coefficients of the padded quartic in X.
    p2=(P2,-k6)
    p1=add(add(scale(p2,al),(be*p3,)),(ga*k6,))
    p0=add(add(scale(p2,al0),(be0*p3,)),(ga0*k6,))
    quartic=(p0,p1,p2,(p3,),(k6,))
    def at(i):
        return quartic[i] if 0<=i<=4 else ()
    # Check the two original normalized moments independently.
    for j in (2,3):
        moment=()
        for i,pi in enumerate(quartic):
            moment=add(moment,scale(pi,a**i/(i+j)))
        need(not moment,"padded quartic original moment "+str(j))
    # Multiply by X^2 - S X + B directly in the second variable.
    odd=(-S,)
    # B has zero constant coefficient.
    B=(K(0),K(1))
    pad_residuals=[]
    for i in range(7):
        residual=sub(add(add(at(i-2),mul(odd,at(i-1))),mul(B,at(i))),(k[i],))
        if i>=3:
            need(not residual,"exact upper factor coefficients")
        else:
            pad_residuals.append(pad(residual,CAP_B+1))

    P0,P1=coeff(p0,0),coeff(p1,0)
    expected=(
        (-k[0],P0,-al0*k6),
        (-S*P0-k[1],P1+S*al0*k6,-al*k6),
        (P0-S*P1-k[2],P2+S*al*k6-al0*k6,-k6),
    )
    need(tuple(pad_residuals)==expected,"all nine padded k2,k1,k0 coefficients")
    need(all(v[-1] for v in pad_residuals),"three degree-two leading coefficients")
    r0,r1,r2=map(trim,pad_residuals)
    g21,b1,b2=gcd_checked(r2,r1,"k2,k1")
    g,c1,c2=gcd_checked(g21,r0,"k2,k1,k0")
    proof=dict(S=export_poly((S,),K)[0],
               padded_k2_k1_k0=[export_poly(pad_residuals[i],K) for i in (2,1,0)],
               first_gcd=export_poly(g21,K),
               first_bezout=[export_poly(b1,K),export_poly(b2,K)],
               raw_joint_gcd=export_poly(g,K),
               second_bezout=[export_poly(c1,K),export_poly(c2,K)])
    if g==(K(1),):
        return dict(ans,**proof,status="EXCLUDED_UNIT_GCD")

    need(1<=len(g)-1<=2,"positive gcd cap")
    mask=product(B,(S*S,K(-4)),(a*a-S*a,K(1)))
    need(len(mask)==4,"exact guard degree")
    guarded,w1,w2=gcd_checked(g,power(mask,len(g)-1),"joint exact B guards")
    residual=exact(g,guarded,"split exact guard factors")
    guard_proof=dict(exact_B_guard_product=export_poly(mask,K),
                     guarded_joint_gcd=export_poly(guarded,K),
                     guard_bezout=[export_poly(w1,K),export_poly(w2,K)],
                     unguarded_joint_gcd=export_poly(residual,K))
    if residual==(K(1),):
        return dict(ans,**proof,**guard_proof,status="EXCLUDED_EXACT_B_GUARDS")
    return dict(ans,**proof,**guard_proof,status="OPEN")


def main():
    k=kernel_coefficients()
    E=exceptional_poly(k)
    content,factors=exact_factors(E)
    rows=[one_factor(k,E,f,m,monic) for f,m,monic in factors]
    open_count=sum(row["status"]=="OPEN" for row in rows)
    print(json.dumps(dict(branch="moving-all-proper exceptional L=0 only",
                          coefficients="ascending over Q, then in a",
                          E=export_poly(E),E_degree=len(E)-1,
                          factor_content=str(content),factor_rows=rows,
                          exact_multiply_backs=True,open_factors=open_count,
                          exceptional_scalar_hull_excluded=not open_count),
                     sort_keys=True,separators=(",",":")))


if __name__=="__main__":
    main()
