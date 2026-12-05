from itertools import permutations
import sys
import sympy as s


q,r,c,X,T,x,y,z=s.symbols("q r c X T x y z")
F=s.Rational


def eq(a,b=0):
    assert s.cancel(a-b)==0


def determinant(A,mode):
    if mode=="standard":
        return s.factor(A.det())
    n=A.rows
    return s.factor(sum((-1)**sum(p[i]>p[j] for j in range(n) for i in range(j)) *
                        s.prod(A[i,p[i]] for i in range(n)) for p in permutations(range(n))))


def resultant(a,b,var,mode):
    if mode=="standard":
        return s.factor(s.resultant(a,b,var))
    p=s.Poly(a,var); q=s.Poly(b,var)
    m,n=p.degree(),q.degree()
    S=s.zeros(m+n)
    for i in range(n):
        for j,v in enumerate(p.all_coeffs()): S[i,i+j]=v
    for i in range(m):
        for j,v in enumerate(q.all_coeffs()): S[n+i,i+j]=v
    return s.factor(S.det(method="domain-ge"))


P5=5*r*r-22*r+5


def red(f):
    n,d=s.fraction(s.cancel(f))
    n=s.rem(n,P5,r); d=s.rem(d,P5,r)
    return s.factor(s.rem(n*s.invert(d,P5,r),P5,r))


def first3(mode):
    t=1/(2*(1-q)); u=-r*r*(3-r)/(2*(1-q)*(1-3*r))
    v=-r*r*(1+r-4*q)/(2*(1-q)*(1-3*r))
    da=1-t; db=r-u-v; k=(1-q)*(1-3*q)/3
    L=s.factor((da*(r-X)+(db+v*t/u)*(X-1))/(r-1))
    U=s.factor(((t*q**3+da-F(1,4))*(r-X)/t+
                (u*q**3+v+db*r**3-r**4/4)*(X-1)/u)/(r-1))
    A=s.Matrix([[q-c,1-c,r-c],
                [q*q-c*c-k,1-c*c,r*r-c*c],
                [q**3-c**3-U.subs(X,c),1-c**3,r**3-c**3]])
    rhs=s.Matrix([-c*c/2,-F(2,3)*c**3,-F(3,4)*c**4])
    D0=r*(1+r)+c*(3*r*r-14*r+3)
    D=determinant(A,mode)
    eq(D,-(r-c)*(c-1)*(q-1)*(r-1)*D0/(6*(r-3)))
    nums=[]
    for j in range(3):
        B=A.copy(); B[:,j]=rhs; nums.append(determinant(B,mode))
    eq(nums[0],c*c*(r-c)*(c-1)*(r-1)*(c*c-2*(1+r)*c+6*r)/12)
    eq(nums[2],-c*c*(r-c)*(c-1)**2*(q-1)*((r-3)*c-3*r+5)/(12*(r-3)))
    # The first two equations solve for y,z once the first tap x is fixed.
    B=A[:2,1:]
    R=rhs[:2,0]-A[:2,0]*x
    y0,z0=map(s.factor,B.inv()*R)
    if mode=="standard":
        vals=[s.factor(n/D) for n in nums]
    else:
        equation=s.factor(A[2,0]*x+A[2,1]*y0+A[2,2]*z0-rhs[2])
        v0=s.factor(-equation.subs(x,0)/s.diff(equation,x))
        vals=[v0,s.factor(y0.subs(x,v0)),s.factor(z0.subs(x,v0))]
        for j in range(3): eq(vals[j],nums[j]/D)
    x0,y1,z1=vals
    residual=s.factor(t*y1+u*z1+(c-x0-y1-z1-L.subs(X,c))*x0)
    Q=r*r-6*r+1
    eq(residual,-3*c*c*(r-c)*(c-1)*(c*Q+2*r*(1+r))**2 /
                (4*(q-1)*(3*r-1)*D0**2))
    cc=-2*r*(r+1)/Q
    eq(D0.subs(c,cc),-r*(r+1)*P5/Q)
    H=(4*r*r+4*r**3+(-8*r+16*r*r-8*r**3)*X+
        (1-r-r*r+r**3)*X**2)/((1-3*r)*Q)
    eq(H.subs(X,1),1);eq(H.subs(X,r),u/t)
    eq(H.subs(X,cc),(x0/t).subs(c,cc))
    # c=0 necessitates r=-1; actual Ah residual with free x.
    Ah=s.factor(t*y0+u*z0+(c-x-y0-z0-L.subs(X,c))*x)
    eq(Ah.subs(c,0).subs(r,-1),4*x*x*(q-1)/3)
    # Singular consistency: zero N1,N3 and c != 0.
    cs=(5-3*r)/(3-r)
    eq((c*c-2*(1+r)*c+6*r).subs(c,cs),-P5/(r-3)**2)
    eq(cs-5*(1+r)/4,P5/(4*(3-r)))
    cs=5*(1+r)/4
    As=s.factor(red(s.Poly(Ah.subs(c,cs),x).nth(2)))
    Bs=s.factor(red(s.Poly(Ah.subs(c,cs),x).nth(1)))
    Cs=s.factor(red(s.Poly(Ah.subs(c,cs),x).nth(0)))
    eq(As,(q-1)*(5*r-7)/45);eq(Bs,5*(r+1)/18)
    eq(Cs,5*(7*r-5)/(72*(q-1)))
    eq(red(Bs*Bs-4*As*Cs))
    root=s.factor(red(-Bs/(2*As)));eq(root,-5*(3*r-5)/(16*(q-1)))
    Hs=((15*r-57)*X**2+(90-30*r)*X+15*r-25)/8
    eq(Hs.subs(X,1),1)
    eq(red(Hs.subs(X,r)-u/t))
    eq(red(Hs.subs(X,cs)-root/t))
    return H,cc,Hs,cs


def first_exterior(mode,H,cc,Hs,cs):
    def J(p): return s.integrate(p,(X,0,T))
    def primitive_num(p):
        n,d=s.fraction(s.factor(p))
        h=s.Poly(n,T)
        k=min(m[0][0] for m in h.terms())
        return s.factor(n/T**k)
    V=(X-1)*(X-r)*(X-cc)
    a=primitive_num(T*J(H)-J(X*H))
    b=primitive_num(J(V)*H.subs(X,T)-V.subs(X,T)*J(H))
    eq(resultant(a,b,T,mode),
       576*r**6*(r-3)**2*(r-1)**4*(r+1)**2*(3*r-1)**2*P5**2)
    F0=s.factor(red((T*J(Hs)-J(X*Hs))/T**2))
    eq(red(F0-(5*r-19)*(T-cs)**2/32))
    eq(red(J(Hs).subs(T,cs)))
    eq(red(Hs.subs(X,cs)),5*(3*r-5)/8)
    eq(red(cs**2/10-r))
    eq(4*cs/5,1+r)


if __name__=="__main__":
    mode,=sys.argv[1:]
    assert mode in ("standard","direct")
    first_exterior(mode,*first3(mode))
    print("actual third cubic ghost: regular square residual, c=0 impossibility, singular double root")
    print("exactly-three-prior exterior: guarded resultant, singular repeated-clock zero diagonal")
