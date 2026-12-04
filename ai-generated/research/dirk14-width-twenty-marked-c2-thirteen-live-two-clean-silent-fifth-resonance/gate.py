"""Exact quartic fitting obstructions over the fixed Lobatto-root field."""
import sys
import sympy as s

mode = sys.argv[1]
assert mode in ("fast","direct")
t,d,q,r = s.symbols("t d q r")
D = 429*t**6-1287*t**5+1485*t**4-825*t**3+225*t**2-27*t+1
P,rem=s.div(D,t-r,t)
assert s.expand(rem-D.subs(t,r))==0

def sylvester(a,b,x):
    A,B=s.Poly(a,x).all_coeffs(),s.Poly(b,x).all_coeffs()
    m,n=len(A)-1,len(B)-1
    if not (m and n):
        return s.resultant(a,b,x)
    rows=[[0]*i+A+[0]*(n-1-i) for i in range(n)]
    rows += [[0]*i+B+[0]*(m-1-i) for i in range(m)]
    return s.Matrix(rows).det(method="domain-ge")

def resultant(a,b,x):
    return s.resultant(a,b,x) if mode=="fast" else sylvester(a,b,x)

def absmod(x,p):
    return int(s.numer(x))*pow(int(s.denom(x)),-1,p)%p

def modpoly(f,x,p):
    return s.Poly.from_list([absmod(c,p) for c in s.Poly(f,x,domain=s.QQ).all_coeffs()],x,modulus=p)

def finite_sylvester(a,b,p):
    A=[int(c)%p for c in a.all_coeffs()]
    B=[int(c)%p for c in b.all_coeffs()]
    m,n=len(A)-1,len(B)-1
    M=[[0]*i+A+[0]*(n-1-i) for i in range(n)]
    M += [[0]*i+B+[0]*(m-1-i) for i in range(m)]
    for j in range(m+n):
        i=next((i for i in range(j,m+n) if M[i][j]),None)
        if i is None:
            return False
        M[j],M[i]=M[i],M[j]
        pinv=pow(M[j][j],-1,p)
        for k in range(j+1,m+n):
            c=M[k][j]*pinv%p
            if c:
                M[k]=[(a-c*b)%p for a,b in zip(M[k],M[j])]
    return True

places=[]
for p in (1237,1361):
    assert s.isprime(p) and 429%p
    dp=s.Poly(D,t,modulus=p)
    roots=[a for a in range(p) if not dp.eval(a)]
    assert dp.degree()==6 and len(roots)==6
    places.append((p,roots))

def certify(j,jacobi):
    c3,c2,c1,c0=(20,120,240,120) if j==2 else (24,180,480,360)
    if jacobi:
        W=((7-q)*(6-q)*(5-q)*(4-q)*t**4-c3*(6-q)*(5-q)*(4-q)*t**3
           +c2*(5-q)*(4-q)*t**2-c1*(4-q)*t+c0)
        assert s.expand(t*(1-t)*s.diff(W,t,2)+(j-(1-q)*t)*s.diff(W,t)+4*(4-q)*W)==0
        if j==3:
            assert s.expand(W.subs(q,1)-360*(t-1)**4)==0
            W3=s.Poly(W.subs(q,3),t).monic().as_expr()
            assert s.expand(s.diff(W3,t,2)-12*(t-s.Rational(3,2))**2-3)==0
    else:
        W=t**4-c3*t**3+c2*t**2-c1*t+c0
        assert s.expand(t*s.diff(W,t,2)+(j-t)*s.diff(W,t)+4*W)==0
    V=s.Poly(W,t)
    F=s.Poly((t**2 if j==2 else t*((1-t) if jacobi else 1))*s.diff(W,t),t)
    F=s.Poly(F.as_expr()-F.nth(1)*t*W/c0,t)
    assert F.nth(0)==F.nth(1)==0 and V.nth(0)==c0
    F2=F.nth(2)
    eF2={(2,True):-240*(4-q),(2,False):-240,
         (3,True):-280*(q-4)*(q-1),(3,False):-280}
    assert s.expand(F2-eF2[(j,jacobi)])==0
    G=s.Poly(P.subs(t,d*t),t)
    A=G.nth(0)/c0
    B=(G.nth(1)-A*V.nth(1))/c0
    R={k:s.expand(c0*c0*(G.nth(k)-A*V.nth(k)-B*V.nth(k-1))) for k in range(2,6)}
    trim=(q-4)*((q-1) if j==3 else 1) if jacobi else 1
    E=[s.Poly(F2*R[k]-F.nth(k)*R[2],d,q,r).primitive()[1].exquo(s.Poly(trim,d,q,r)).as_expr()
       for k in range(3,6)]
    assert [s.degree(e,d) for e in E]==[3,4,5]
    results=[s.rem(resultant(E[0],e,d),D.subs(t,r),r) for e in E[1:]]
    if jacobi:
        assert [s.degree(f,q) for f in results]==[12,15]
        f=(q-4)**2*(q-5)**3*((q-3) if j==3 else 1)
        results=[s.Poly(v,q,r).exquo(s.Poly(f,q,r)).as_expr() for v in results]
        degrees=[7,10] if j==2 else [6,9]
        assert [s.degree(f,q) for f in results]==degrees
    else:
        assert [s.degree(f,q) for f in results]==[0,0]
    for p,roots in places:
        for a in roots:
            if not jacobi:
                assert all(absmod(f.subs(r,a),p) for f in results)
                continue
            fl=[modpoly(f.subs(r,a),q,p) for f in results]
            assert [f.degree() for f in fl]==degrees
            assert (s.gcd(*fl).degree()==0) if mode=="fast" else finite_sylvester(*fl,p)

for j in (2,3):
    for jacobi in (True,False):
        certify(j,jacobi)
print("Both Jacobi quartics and both Laguerre quartics excluded by fixed-root exact resultants.")
