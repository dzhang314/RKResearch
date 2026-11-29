"""Exact rank-one exits for the exceptional exterior forward head."""
from sympy import QQ, Poly, symbols, Rational, expand, factor, cancel, factor_list, rem, resultant, jacobi, Matrix
from pathlib import Path
import importlib.util
from sympy import CRootOf, AlgebraicNumber
a,b,r,y=symbols('a b r y')
P=lambda x:24*x**3-55*x**2+40*x-10
base=Path(__file__).resolve().parent.parent
spec=importlib.util.spec_from_file_location('physical_exterior',base/'erk12-twenty-eight-forward-exterior-alias'/'check.py')
front=importlib.util.module_from_spec(spec)
spec.loader.exec_module(front)
small8=[front.rho(t)for t in front.trees(8)if all(front.sz(c)<=5 for c in t)]
pool=[front.p(h,8)for h in front.s6+front.s7]+small8
assert len(small8)==47
assert all(not front.ev(h,front.Z) and not front.ev(h,front.z)for h in pool)
assert front.rank(pool)==6
print('actual exceptional F8 low-child union is exactly X(X-d_*)P5')

P_mu=lambda t:24*t**3+17*t**2+2*t-1
assert expand(P_mu(y)-P(y+1))==0
F1=-(-12*a**3*r + 6*a**3 + 16*a**2*r**2 + 26*a**2*r - 8*a**2 - 48*a*r**2 - 12*a*r + 33*r**2 + 3*r)
F2=-3*r*(-6*a**3 + 8*a**2*r + 20*a**2 - 29*a*r - 15*a + 24*r)
F3=2*r*(18*a**3 - 30*a**2*r - 48*a**2 + 10*a*r**2 + 76*a*r + 30*a - 15*r**2 - 45*r)
# E1 normalized by the same factor as Fj.
Ee1=expand(6*r*(r-1)/a-24*(2*r-1)*(a*a/4-(1+r)*a/3+r/2))
T=36*a**4*r - 72*a**4 - 96*a**3*r**2 + 96*a**3*r + 192*a**3 + 80*a**2*r**3 + 100*a**2*r**2 - 460*a**2*r - 120*a**2 - 240*a*r**3 + 336*a*r**2 + 288*a*r + 165*r**3 - 354*r**2 + 45*r
def ort(n):
    return Poly(jacobi(n,1,1,2*y-1),y).monic().as_expr()
R4,R5,R6=(ort(n)for n in (4,5,6))
M=cancel(Matrix([[p.subs(y,t)for p in (R4,R5,R6)]for t in (a,b,r)]).det()/((a-b)*(a-r)*(b-r))).expand()
assert Poly(M,b).degree()>=0
print('base equations and Vandermonde quotient',Poly(T,r).degree(),Poly(M,b).degree(),flush=True)
def homogeneous(P):
    f=Poly(P,b); n=f.degree()
    return expand(sum(coeff*F2**k[0]*F1**(n-k[0]) for k,coeff in f.terms()))
MH=homogeneous(M)
print('mesh substitution degrees',Poly(MH,a).degree(),Poly(MH,r).degree(),flush=True)
Res=factor_list(resultant(T,MH,r))
print('rank/mesh resultant factors',[(Poly(f,a).degree(),m)for f,m in Res[1]],flush=True)
# Keep algebraic g of bounded degree using gcds over fibers. Extra constant conditions are tested later.
for label,g in [('r=a',T.subs(r,a)),('r=b',resultant(T,F2-r*F1,r))]:
 ff=factor_list(g)
 print(label,[(m,Poly(f,a).degree(),f if Poly(f,a).degree()<10 else 'large')for f,m in ff[1]],flush=True)
q0=a*a*(a*a/4-(1+r)*a/3+r/2)
kap=r*r*(3-2*r)
kappa=[cancel(4*(r**i-kap)/(r*r*(r-1)**2))for i in range(1,5)]
E=[(i+1)*(a**i-q0*k)*3*r*(r-1)/a**2 for i,k in enumerate(kappa,1)]
assert cancel(E[0]-Ee1)==0
assert all(cancel(E[i+1]-a*E[i]-g)==0 for i,g in enumerate([F1,F2,F3]))
assert factor(F1*F3-F2**2+r*(-3*a*a+4*a*r+4*a-6*r)*T)==0
# When the exterior forward clock itself occurs among the scalar labels and
# would be first effective with a rank-one image, the next new primitive has
# zero defect. Its modified observation would have to be a single integral.
al=CRootOf(P(y),0)
K=QQ.algebraic_field(al)
Eraw=[cancel(e*a**2/(3*r*(r-1)))for e in E]
ml=[cancel(Eraw[i]*Eraw[i+2]-Eraw[i+1]**2).as_numer_denom()[0]for i in (0,1)]
early=[Poly(f.subs(a,1-al),r,domain=K)for f in ml]
assert early[0].gcd(early[1]).monic()==Poly(1,r,domain=K)
print('exterior scalar label present: two exact pure-integral Hankel minors have unit gcd')

def fiber(label,rawf,geq):
    fp=Poly(rawf,a,domain=QQ).monic()
    if fp.degree()==1:
        aa=-fp.nth(0); A=QQ
        def convert(c):return A.convert(cancel(c.subs(a,aa)))
    else:
        aa=CRootOf(fp,0)
        A=QQ.algebraic_field(AlgebraicNumber((fp,aa)))
        def convert(c):return A.new(rem(Poly(c,a,domain=QQ),fp).all_coeffs())
    RR=Poly(r,r,domain=A)
    def lift(v):
        return Poly.from_list([convert(c)for c in Poly(v,r).all_coeffs()],r,domain=A)
    if aa==0 or aa==1 or (Poly(R5.subs(y,a),a,domain=QQ).rem(fp).is_zero):
        return ['excluded a']
    aa0=lift(a)
    G=lift(T).gcd(lift(geq)).monic()
    ds=[lift(r*(r-1)*F1*F2*(F2-a*F1))] # a, b, a-b, r and leading guards
    if label=='distinct':
        ds.extend([lift(r-a),lift(F2-r*F1)])
    orig=G.degree()
    for d0 in ds:
        while G.degree()>0:
            s=G.gcd(d0)
            if s.degree()<=0:break
            G=G.exquo(s)
    if G.degree()==0:
        return [orig,'after guards 0']
    R=lambda x:x.rem(G)
    ap=R(lift(a))
    ff1=R(lift(F1)); ff2=R(lift(F2))
    bp=R(ff2*ff1.invert(G))
    Rp=Poly(0,r,domain=A)
    for c in Poly(R5,y).all_coeffs():Rp=R(Rp*bp+Poly(c,r,domain=A))
    if not Rp:
        return [orig,G.degree(),'b forbidden Lobatto']
    e1=R(lift(expand(a*Ee1))*aa0.invert(G))
    H=R(ff1-(bp-ap)*e1)
    Pv=R(bp**2*lift(R5.subs(y,a))*H)
    Qv=R(ff1*ap**2*Rp)
    c1=Pv-Qv; c0=R(bp*Pv-ap*Qv)
    match=R(-24*c0**3+17*c0**2*c1-2*c0*c1**2-c1**3)
    common=G.gcd(match)
    return [orig,G.degree(),'C norm gcd',common.degree(),str(common.as_expr())[:500]]
tables=[('distinct',MH,Res[1]),('r=a',r-a,factor_list(T.subs(r,a))[1]),('r=b',F2-r*F1,factor_list(resultant(T,F2-r*F1,r))[1])]
expected=[
 [2,'after guards 0'],['excluded a'],[1,'after guards 0'],
 [2,'after guards 0'],[1,1,'C norm gcd',0,'1'],
 ['excluded a'],[1,'after guards 0'],[1,1,'C norm gcd',0,'1'],
 ['excluded a'],[1,'after guards 0'],[1,'after guards 0'],['excluded a'],
 [1,'after guards 0'],[0,'after guards 0'],[1,'after guards 0']]
rows=[]
for label,geq,fac in tables:
  for q,m in fac:
    out=fiber(label,q,geq)
    rows.append(out)
    print('fiber',label,Poly(q,a).degree(),m,out,flush=True)
assert rows==expected
print('all exceptional rank-one exterior-absent fibres excluded exactly')
