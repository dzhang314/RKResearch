"""Exact proper-pair repeated fourth collision."""
import sys
import sympy as s
mode=sys.argv[1]
assert mode in ("fast","direct")
x,t,e,r=s.symbols("x t e r")
D=429*x**6-1287*x**5+1485*x**4-825*x**3+225*x**2-27*x+1
P,rem=s.div(D,x-r,x)
assert s.expand(rem-D.subs(x,r))==0
W=5*(84*e-7)*t**3+5*(12-156*e)*t**2+5*(84*e-6)*t+4-60*e
J=lambda f,v:s.Poly(f,v).integrate().as_expr()
def fmod(z,p):
    return int(s.numer(z))*pow(int(s.denom(z)),-1,p)%p
def mp(f,v,p):
    return s.Poly.from_list([fmod(z,p) for z in s.Poly(f,v).all_coeffs()],v,modulus=p)
def finite_det(A,B,p):
    ca=[int(a)%p for a in A.all_coeffs()]
    cb=[int(b)%p for b in B.all_coeffs()]
    m,n=len(ca)-1,len(cb)-1
    M=[[0]*i+ca+[0]*(n-1-i) for i in range(n)]
    M += [[0]*i+cb+[0]*(m-1-i) for i in range(m)]
    for j in range(m+n):
        k=next((k for k in range(j,m+n) if M[k][j]),None)
        if k is None:
            return False
        M[j],M[k]=M[k],M[j]
        v=pow(M[j][j],-1,p)
        for k in range(j+1,m+n):
            c=M[k][j]*v%p
            M[k]=[(x-c*y)%p for x,y in zip(M[k],M[j])]
    return True
xp=J(x*P,x)

for p in (1237,1361):
    assert s.isprime(p) and 429%p
    dp=mp(D,x,p)
    roots=[a for a in range(p) if not dp.eval(a)]
    assert dp.degree()==6 and len(roots)==6 and 0 not in roots
    X=mp(t,t,p)
    for a in roots:
        pp,ip=[mp(f.subs(r,a),x,p) for f in (P,xp)]
        eta=int(ip.eval(a))*pow(a*a*int(pp.eval(a))%p,-1,p)%p
        assert eta
        U=mp(W.subs(e,eta),t,p).monic()
        H=mp(J((X*(X-1)*U).as_expr(),t),t,p)
        assert U.degree()==3 and H.degree()==6
        assert (s.gcd(U,H).degree()==0) if mode=="fast" else finite_det(U,H,p)
print("The genuine repeated-fourth primitive collision is impossible at every fixed place.")
