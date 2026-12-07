"""Nonsingular exact fifth-profile state and finite-scale nonidentity certificates."""
import contextlib
import io
import runpy
from pathlib import Path
from itertools import permutations
import sympy as s
from flint import nmod_poly as Mod
prev=Path(__file__).resolve().parent.parent/"erk12-late-surplus-one-adjoint-solitary-five-active-ninth-repeat-next-profile"/"check.py"
with contextlib.redirect_stdout(io.StringIO()):
    d=runpy.run_path(str(prev))
X,Y,E0,E2,x,uy,ky,vy,U,Q,B,H,J,D,M,C,guard0=[d[k] for k in ("X","Y","E0","E2","x","uy","ky","vy","U","Q","B","H","J","D","M","C","guard")]
simp=lambda f:s.factor(s.cancel(f))
rr=[[simp(e[0]/((X-2)*(X-x))),e[1],e[2]] for e in (E0,E2)]
det=simp(rr[0][0]*rr[1][1]-rr[1][0]*rr[0][1])
L=s.Poly(s.cancel(det.as_numer_denom()[0]/(X-Y)),X,Y,domain=s.QQ)
assert L.degree_list()==(1,18)
ng=simp(rr[0][1]*rr[1][2]-rr[0][2]*rr[1][1])
nk=simp(rr[1][0]*rr[0][2]-rr[0][0]*rr[1][2])
guard=s.Poly(s.cancel(guard0*X*(X-1)*(X-2)*(X-Y)*(D*X-Y*(Y-2)*(2*Y-5))),X,Y,domain=s.QQ)
def sat(f):
    f=s.Poly(f,X,Y,domain=s.QQ)
    while True:
        d=f.gcd(guard)
        if d.total_degree()==0:return f
        f=f.exquo(d)
gg= sat(ng.as_numer_denom()[0]);kk=sat(nk.as_numer_denom()[0])
lc=s.Poly(L.as_expr(),X).nth(1);cc=s.Poly(L.as_expr(),X).nth(0)
assert s.Poly(lc,Y).gcd(s.Poly(cc,Y)).degree()==0
res=[s.resultant(L.as_expr(),f.as_expr(),X) for f in (gg,kk)]
fac=s.factor_list(s.gcd(*res))[1]
assert len(fac)==2 and sorted((s.degree(f,Y),m) for f,m in fac)==[(8,1),(14,1)]
q8,q14=[f for f,m in sorted(fac,key=lambda a:s.degree(a[0],Y))]
assert s.Poly(q8,Y).count_roots(-s.oo,s.oo)==0
assert s.Poly(q14,Y).gcd(s.Poly(lc,Y)).degree()==0
assert s.rem(L.as_expr().subs(X,1),q14,Y)==0
g=simp(ng/det);k=simp(nk/det)
print("Exact guarded Cramer singular locus: degree-eight factor has no real roots, degree-fourteen factor forces b=1. Both excluded; g_b and k_b uniquely rational.")
q0=simp(-s.Rational(1,4)+(X-1)*(vy/Y+s.Rational(1,4))/(Y-1))
G0=X*(X-2)*(X-x)*q0;JQ=s.integrate(Q,X)
a=simp((g-G0)/M);eta=simp((JQ-g+4*k/5)/M)
rho=simp(G0.subs(X,Y)/JQ.subs(X,Y));comb=simp(a+rho*eta)
R=s.symbols("R")
IM=s.integrate(M,X).subs(X,R*Y)
IG=s.integrate(G0-rho*JQ,X).subs(X,R*Y)
eq=simp(IG+comb*IM)
CX=s.Poly(s.cancel(eq.as_numer_denom()[0]/(R**2*(R-1)**2*Y**4)),X,Y,R,domain=s.QQ)
assert CX.degree_list()==(1,27,2)
C1=s.Poly(CX.as_expr(),X).nth(1);C0=s.Poly(CX.as_expr(),X).nth(0)
assert s.Poly(C1,Y,R).degree(Y)==26 and s.Poly(C0,Y,R).degree(Y)==27
print("The second truthful primitive numerator is exactly affine in fifth label, multidegree (1,27,2); only nonzero Y and fixed-ratio factors removed.")
def terms(f):
    a,b=s.cancel(f).as_numer_denom()
    return [s.Poly(q,X,Y).terms() for q in (a,b)]
gt,kt=terms(g),terms(k)
for p in (1321,10000019):
    assert s.isprime(p)
    t=Mod([0,1],p);one=Mod([1],p);zero=Mod([0],p);iv=lambda a:pow(int(a)%p,-1,p);cv=lambda a:int(s.numer(a))*iv(s.denom(a))%p
    fixed=132*t**5-330*t**4+300*t**3-120*t*t+20*t-1
    nodes=[int(a) for a,m in fixed.roots() if m==1]
    assert fixed.degree()==5 and len(set(nodes))==5 and 0 not in nodes and 1 not in nodes and iv(2) in nodes
    def evalpoly(f,r):
        q=zero
        for (i,j),c in s.Poly(f,Y,R).terms():
            q+=cv(c)*pow(r,j,p)*t**i
        return q
    def er0(terms,x0,y0):
        a,b=[sum(cv(c)*pow(x0,i,p)*pow(y0,j,p) for (i,j),c in q)%p for q in terms]
        return a*iv(b)%p
    JJ=lambda z:z**3*(3*z*z-15*z+20)*iv(48)%p
    FF=lambda z:z*(132*z**5-330*z**4+300*z**3-120*z*z+20*z-1)%p
    def marker0(w,y,b):
        x0=y*(y-2)*(2*y-5)*iv(3*y*y-15*y+20)%p
        sc=w*iv(y)%p;C0=6*y**4-60*y**3+225*y*y-360*y+200
        v0=-y**3*(y*y-10*y+20)*iv(4*C0)%p;u0=(y-2)*v0%p
        U0=y**3*(y-2)*(y-1)*(y*y-6*y+10)**2*iv(2*C0)%p
        k0=(JJ(y)-5*iv(4)*U0)%p
        de=FF(2*sc)*iv(JJ(2))%p;dx=FF(x0*sc%p)*iv(JJ(x0))%p
        beta=(dx-de)*iv(x0-2)%p;dm=lambda z:(de+(z-2)*beta)%p
        q1=(FF(sc)-JJ(1)*dm(1))*4%p;qy=-k0*dm(y)*iv(u0)%p
        q=(q1*(b-x0)*(b-y)*iv((1-x0)*(1-y))+qy*(b-1)*(b-x0)*iv((y-1)*(y-x0)))%p
        ub=er0(gt,b,y)*iv(b-x0)%p;kb=er0(kt,b,y)
        return (q*ub+dm(b)*kb-FF(sc*b%p))%p
    for w,z in permutations(nodes,2):
        r0=z*iv(w)%p;l,q=evalpoly(C1,r0),evalpoly(C0,r0)
        assert (l.degree(),q.degree())==(26,27) and l.gcd(q).degree()==0
        y=3;b=-int(q(y))*iv(l(y))%p
        assert marker0(w,y,b)!=0
    print(f"{p}: all 20 fixed interior pairs give coprime degree-26/27 coefficient polynomials; at Y=3 their exact fifth-label substitution gives nonzero marker (nonidentity only).")
    def py(f):return Mod([cv(c) for c in s.Poly(f,Y).all_coeffs()[::-1]],p)
    for mode in ("resonance","third"):
        count=0;used=set()
        for w in nodes:
            for a0 in [1]+nodes:
                if w==a0:continue
                if mode=="resonance" and w==iv(2) and a0==1:continue
                r0=a0*iv(w)%p
                f=t-2*iv(r0) if mode=="resonance" else (2-3*r0)*t*t+(-9+15*r0)*t+10-20*r0
                assert f.degree()==(1 if mode=="resonance" else 2)
                def inv(z):
                    if not isinstance(z,Mod):z=int(z)*one
                    gg,a,_=z.xgcd(f)
                    if gg!=one:raise ValueError(repr(gg))
                    assert (a*z)%f==one
                    return a%f
                def rat(z):
                    a,b=s.cancel(z).as_numer_denom()
                    return py(a)*inv(py(b))%f
                xx=rat(x);u0=rat(uy);k0=rat(ky);sc=w*inv(t)%f
                Jj=lambda z:(z**3*(3*z*z-15*z+20)*iv(48))%f
                Fj=lambda z:(z*(132*z**5-330*z**4+300*z**3-120*z*z+20*z-1))%f
                de=Fj(2*sc)*inv(Jj(2*one))%f;dx=Fj(xx*sc%f)*inv(Jj(xx))%f
                slope=(dx-de)*inv(xx-2)%f;dm=lambda z:(de+(z-2)*slope)%f
                q1=(Fj(sc)-Jj(one)*dm(one))*4%f;qy=-k0*dm(t)*inv(u0)%f
                A=lambda z:(q1*(z-xx)*(z-t)*inv((one-xx)*(one-t)%f)+qy*(z-one)*(z-xx)*inv((t-one)*(t-xx)%f))%f
                def evr(terms,b):
                    a,d=[sum([cv(c)*pow(b,i,p)*t**j for (i,j),c in q],zero)%f for q in terms]
                    return a*inv(d)%f
                for b in (3,6):
                    try:
                        ub=evr(gt,b)*inv(b-xx)%f;kb=evr(kt,b)
                        exp=(ub*A(b)+kb*dm(b)-Fj(b*sc))%f
                        if f.gcd(exp)==one:
                            count+=1;used.add(b);break
                    except ValueError:continue
                else:raise AssertionError(("no marker nonidentity sample",w,a0,mode))
        assert count==(24 if mode=="resonance" else 25)
        print(f"{p}, fixed {mode}: all {count} admissible linear/quadratic candidate quotients have a unit marker evaluation at b in {sorted(used)}; nonidentity only.")
print("All five active physical abscissae in the last five-active chronology belong to finite algebraic sets. No exhaustive root elimination or unrestricted lower-bound change claimed.")
