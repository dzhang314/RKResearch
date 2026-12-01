"""Symmetric S-plane exact characteristic-zero field and true late determinant checks."""
import sympy as S
Q=S.Rational
Y,l,t=S.symbols('Y l t')
G=lambda x:x**5-5*x**4/2+25*x**3/11-10*x*x/11+5*x/33-Q(1,132)
H=lambda x:x**4-2*x**3+4*x*x/3-x/3+Q(1,42)
A=-t**2*(t-l)**2*(2*l*t-3*l-4*t+5)/(l-1)**3
B=-t**2*(t-1)**2*(-5*l*l+4*l*t+3*l-2*t)/(l**3*(l-1)**3)
nu=lambda l:l**3*(6*l*l-15*l+10)
n=lambda x:S.numer(S.cancel(x))
F0=n((nu(l)*(G(t)-G(l)*B)-G(l)*A)/(t-l))
F0=S.Poly(F0,l,t,domain=S.QQ).clear_denoms()[1].as_expr()
F=S.Poly(F0,t)
R=n(((t-Q(1,2))*G(t)*H(l)-(l-Q(1,2))*G(l)*H(t))/(t-l))
print("polys degrees",F.degree(),S.degree(R,t),flush=True)
print("F factors",[(S.degree(g,l),S.degree(g,t),e)for g,e in S.factor_list(F0,l,t)[1]],flush=True)
print("F at mirror",S.factor(F0.subs(t,1-l)),flush=True)
print('true symmetric early resultant',[(str(g)if S.degree(g,l)<8 else S.degree(g,l),e)
    for g,e in S.factor_list(S.resultant(F0,R,t),l)[1]],flush=True)

ff=S.factor_list(S.resultant(F0,R,t),l)[1]
Base=[S.Poly(g,l,domain=S.QQ).clear_denoms()[1] for g,e in ff if S.degree(g,l)>4]
assert sorted(g.degree()for g in Base)==[5,20] and all(g.is_irreducible for g in Base)
assert sorted((S.degree(g,l),e)for g,e in ff)==[(1,4),(4,4),(5,1),(20,1)]
assert all(S.degree(g,l)>4 or S.rem(132*G(l),g,l)==0 for g,e in ff)
R=S.Poly(R,l,t,domain=S.QQ).clear_denoms()[1].as_expr()
B=S.Poly(R,t)
from itertools import permutations
def evalc(cs,x,p):
    aa=0
    for c in cs:aa=(aa*x+c)%p
    return aa
def rat(q,p):
    q=S.Rational(q);return int(q.p)*pow(int(q.q),-1,p)%p
def flat(poly):
    return [[(j[0],int(a))for j,a in S.Poly(v,l,domain=S.ZZ).terms()]for v in poly.all_coeffs()]
fpoly,bpoly=flat(F),flat(B)
Gco=S.Poly(G(Y),Y).all_coeffs()
Hco=S.Poly(H(Y),Y).all_coeffs()
def pol(c,x,p):
    return S.Poly.from_list([sum(a*pow(x,j,p) for j,a in row)%p for row in c],Y,modulus=p)
def mr(q,p):
    return S.Poly.from_list(q,Y,modulus=p)
def lin(x,p):
    return mr([1,-x],p)
def gates(p,x,y,N,Gp,tau):
    df=lambda a,b:a*pow(b%p,-1,p)%p
    gg=rat(Q(1,132),p)
    pp=N.exquo(lin(x,p)*lin(y,p))
    U=[i for i in range(p)if pp.eval(i)==0]
    if len(U)!=4 or any(i in (0,1,x,y)or not Gp.eval(i)for i in U):return
    vals=[]
    for q,r,s in permutations([(1-i)%p for i in U],3):
        hs=lin(0,p)*lin(1,p)*lin(r,p)*lin(s,p)
        hsp=hs*mr([1,0],p)
        quo=[]
        for h in (hs,hsp):
            dis=[df(sum(df(int(a)*pow(j,m[0]+1,p),m[0]+1) for m,a in h.terms()),int(Gp.eval(j)))for j in (q,r,s,1)]
            Z,Ap,Bp,Ip=dis
            v1=((r-s)*Z+(s-q)*Ap+(q-r)*Bp)%p
            v2=((1+tau*r)*Bp-(1+tau*s)*Ap+(r-s)*Ip)%p
            quo.append((v1,v2))
        vals.append((quo[0][0]*quo[1][1]-quo[0][1]*quo[1][0])%p)
    if all(vals):return U,vals
    return U,vals
fixtures=[
 (5,197,57,141,[47,79,119,151],[130,119,130,127,119,127,8,192,8,29,192,29,57,21,57,55,21,55,6,68,6,34,68,34]),
 (20,109,95,82,[15,28,48,62],[39,9,39,2,9,2,95,31,95,16,31,16,32,22,32,40,22,40,31,33,31,71,33,71])]
for r,p,x,y,uu,vv in fixtures:
    gp=mr([rat(j,p)for j in Gco],p)
    hp=mr([rat(j,p)for j in Hco],p)
    J=next(k for k in Base if k.degree()==r)
    jj=mr([rat(c,p)for c in J.all_coeffs()],p)
    assert jj.degree()==r and not jj.eval(x) and jj.diff().eval(x)
    assert x not in (0,1) and gp.eval(x) and hp.eval(x)
    A0,B0=pol(fpoly,x,p),pol(bpoly,x,p)
    assert (A0.degree(),B0.degree())==(4,5) and A0.gcd(B0)==lin(y,p)
    assert y not in (0,1,x) and gp.eval(y)
    nu0=x**3*(6*x*x-15*x+10)%p
    assert nu0
    eps=(pow(2,-1,p)-x)*int(gp.eval(x))*pow(int(hp.eval(x))%p,-1,p)%p
    N=lin(pow(2,-1,p),p)*gp+eps*hp
    assert eps and not N.eval(x) and not N.eval(y)
    assert N.eval(0) and N.eval(1) and not N.gcd(N.diff()).degree()
    tau=(132*int(gp.eval(x))*pow(nu0,-1,p)-2)%p
    assert gates(p,x,y,N,gp,tau)==(uu,vv) and all(vv)
    print('checked exact finite place, all 24 true tail determinants',r,p,x,y,uu,vv)
