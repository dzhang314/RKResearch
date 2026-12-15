"""Exact companion to the grouped reverse live chronology note. Run with Python + SymPy."""
import sympy as s
if not __debug__:
    raise RuntimeError("Run without optimization; assertions are the checks.")

X,a,b,y,z,k=s.symbols("X a b y z k")


def eq(lhs,rhs=0):
    assert s.cancel(lhs-rhs)==0


def num(expr):
    return s.fraction(s.cancel(expr))[0]


def J(p,t):
    return sum(c*t**(i+1)/(i+1) for (i,),c in s.Poly(p,X).terms())


def mu(p,t):
    return J(p,t)-p.subs(X,t)


def minor(*columns):
    return s.Matrix.hstack(*columns).det()


def coprime(p,q):
    assert s.gcd(p,q).is_number


def ratio(p,q):
    d=s.cancel(p/q)
    assert d.is_number and d!=0


def supported(p,f):
    # Every irreducible factor of p divides f.
    assert p!=0
    assert s.rem(f,s.Poly(p,b).sqf_part().as_expr(),b)==0


K=[(X-y)*X**j for j in range(3)]
M=s.Matrix([[mu(p,w) for p in K] for w in (y,z)])
D1,D2=[s.cancel(M[:,[0,j]].det()/y**2/(z-y)) for j in (1,2)]
eq(6*D1,y*z-y-z**2+3*z)
eq(24*D2,2*y*y*z-2*y*y+y*z*z-3*z**3+12*z*z)
eq(s.resultant(D1,D2,z),y*y/6912)
eq(mu(X,z),z*(z-2)/2)
eq(mu(X**2,z),z**2*(z-3)/3)
print("Full old rank excluded for any two distinct live clocks.")

# Old rank two, regular branch. Use (6),(7) and the guards of sdirk16-movable-clocks.py.
D=a**3-7*a*a+10*a-2
f=a*a-4*a+2
quadratic=4*a*a-7*a+1
sextic=11*z**6-110*z**5+307*z**4-124*z**3-172*z**2+96*z-12
for B,T,c,l in ((4-a,0,2,4),
                (2*a-1,-2*(a-1)*(3*a-5)/D,2*(a-1)**2/((a-3)*(a-2)),
                 2*(a-1)*(2*a-3)/(a-2)**2)):
    clocks=[1,a,B]
    g=[s.Rational(1,2),-f/2,2*B-1-B**2/2+T*(a-1)]
    frame=s.Matrix([[1,w,h] for w,h in zip(clocks,g)]).det()
    if T==0:
        eq(frame,-(a-3)*(a-2)*(a-1))
    else:
        eq(frame,-(a-3)*(a-2)**2*(a-1)**3/D)
        eq(g[2],-f*(4*a**3-24*a*a+39*a-17)/(2*D))
    Q=X**2-l*X+c
    for w,h in zip(clocks,g):
        eq(Q.subs(X,w),2*Q.subs(X,1)*h)
    for i in range(3):
        Y=clocks[i]
        gate=num(mu(Q,Y))
        coprime(gate,f)  # excludes g2=0, without dividing by it
        p=[(X-Y)*X**j for j in range(3)]
        constraint=[s.Matrix([[h,w*h,u.subs(X,w)] for w,h in zip(clocks,g)]).det()
                    for u in p]
        raw=s.Matrix([[mu(u,w) for u in p] for w in (Y,z)]+[constraint]).det()
        for Z in (v for v in clocks if v!=Y):
            d=num(raw.subs(z,Z))
            gcd=s.gcd(gate,d)
            if T!=0 and i==2:
                ratio(gcd,4*a**3-24*a*a+39*a-17)
            else:
                assert gcd.is_number
        if i==0 and T!=0:
            ratio(gate,quadratic)
            ratio(s.resultant(num(raw),quadratic,a),sextic*(z-1)**2)
            assert s.Poly(num(raw),z).degree()==4
            coprime(s.Poly(num(raw),z).LC(),quadratic)
            assert s.Poly(sextic,z).is_irreducible and s.Poly(sextic,z).count_roots()==6
print("Regular: all six permutations excluded; first live 1 leaves at most six triples.")

# Exceptional branch. Variable k is the sole earlier tap available on the second live row.
H=b*b-4*b+2
A=3+2*(b-1)/H
r=(b**3-6*b*b+12*b-4)/(b*b)
p=[(X-b)*X**j for j in range(3)]
V=[s.Matrix([-J(P,b),-mu(P,y),k*P.subs(X,y)-mu(P,z)]) for P in p]
d,u,v=map(s.cancel,V[1]-r*V[0])
V.extend([s.Matrix([b*d,y*u,z*v]), s.Matrix([b*d,u+(y-1)*d,v+k*u+(z-1-k)*d])])
triples=((0,1,2),(0,1,3),(0,1,4),(0,2,3))
def M(i):
    return minor(*(V[j] for j in triples[i]))

m=[s.cancel(M(i)) for i in range(4)]
eq(m[0].subs(z,b),-b*b*(y-b)**4*y*y*k/24)
coprime(num(r),num(A))
eq(u.subs(y,0),b*r)
eq(v.subs({y:0,z:b}),d+k*b*r)
# y=a, z=1
N=[num(f0.subs({y:A,z:1},simultaneous=True)) for f0 in m]
assert all(s.degree(x,k)==1 for x in N)
G=s.gcd_list([s.resultant(N[0],N[j],k) for j in (1,2,3)])
supported(G,b*(b-1)*(b-2)*H*(b*b-5*b+2)*(b*b-3*b+1))
print("Exceptional: (a,1) excluded; the duplicate-row argument handles b first or second.")

# y=1, z unrestricted after excluding 1 and b.
n=[num(f0.subs(y,1)) for f0 in m[:3]]
assert all(s.degree(x,k)==1 for x in n)
guard=b*b*(b-1)**3*(z-1)*(z-b)
R=[s.cancel(s.resultant(n[0],x,k)/guard) for x in n[1:]]
assert all(s.denom(x).is_number for x in R)
def poly(expr,x,d):
    w=s.Poly(expr,x,domain=s.QQ)
    assert w.degree()==d and w.is_irreducible and w.count_roots()==6
    return w.as_expr()
P=poly(s.cancel(s.resultant(*R,z)/(b-1)**4),b,16)
Z=poly(s.cancel(s.resultant(*R,b)/(z*z-5*z+1)**2),z,16)
lin=s.subresultants(*R,z)[-2]
assert s.degree(lin,z)==1
coprime(s.Poly(lin,z).LC(),P)
assert s.degree(R[1],b)==4
coprime(s.Poly(R[1],b).LC(),z*z-5*z+1)
# Degree-2 z would force b to have degree at most 2*4=8 by R[1], impossible.
print("Exceptional: first live 1 leaves at most six triples; z has degree 16.")
print("Old b necessary polynomial:",s.Poly(P,b).clear_denoms()[1].primitive()[1].as_expr())
print("Live z necessary polynomial:",s.Poly(Z,z).clear_denoms()[1].primitive()[1].as_expr())
