"""Exact first-two + true old debit eliminants in the new dense-F8 scalar chart."""
import sympy as S
Q=S.Rational
Y,l,t=S.symbols('Y l t')
G=lambda x:x**5-5*x**4/2+25*x**3/11-10*x*x/11+5*x/33-Q(1,132)
H=lambda x:x**4-2*x**3+4*x*x/3-x/3+Q(1,42)
num=lambda x:S.Poly(S.numer(S.cancel(x)),l,t,domain=S.QQ)
strip=lambda x:S.factor_list(x)[1]
deg=lambda f: (f.degree(l),f.degree(t))
A=-t**2*(t-l)**2*(2*l*t-3*l-4*t+5)/(l-1)**3
B=-t**2*(t-1)**2*(-5*l*l+4*l*t+3*l-2*t)/(l**3*(l-1)**3)
nu=l**4*(5-3*l)/(5*l-3)
z=-2*l*(l+1)/((l-3)*(3*l-1))
assert S.factor(S.numer(S.cancel(z-l)))==-l*(l-1)*(3*l-5) or S.cancel((z-l)*(l-3)*(3*l-1)+l*(l-1)*(3*l-5))==0
assert S.cancel((z-1)*(l-3)*(3*l-1)+(l-1)*(5*l-3))==0
f0=num(nu*(G(t)-G(l)*B)-G(l)*A)
print('raw first-two old debit',[(fs.as_expr() if sum(deg(fs))<=4 else deg(fs),e)for fs,e in strip(f0)],flush=True)
assert sorted((deg(h),e) for h,e in strip(f0))==[((1,1),1),((5,4),1)]
f=next(h.as_expr() for h,e in strip(f0)if h.degree(t)>2)
assert S.Poly(f0.as_expr(),l,t).rem(S.Poly(l-t,l,t)).is_zero
N0=lambda s:(t-l)*H(s)*G(l)*G(t)+(l-s)*H(t)*G(l)*G(s)+(s-t)*H(l)*G(t)*G(s)
f1=num(N0(z))
print('raw Jacobi z gate',[(fs.as_expr() if sum(deg(fs))<=5 else deg(fs),e)for fs,e in strip(f1)],flush=True)
h=next(h.as_expr()for h,e in strip(f1)if h.degree(t)>2)
small=l*(l-1)*(l-t)*(3*l-5)*(3*l**2*t+2*l**2-10*l*t+2*l+3*t)
assert S.Poly(S.cancel(f1.as_expr()/(h*small)),l,t).total_degree()==0
r=S.resultant(h,f,t)
fl=S.factor_list(r,l)[1]
assert sorted((S.degree(g,l),e)for g,e in fl)==[(1,4),(4,4),(48,1)]
assert all(S.degree(g,l)==48 or S.rem(132*G(l),g,l)==0 for g,e in fl)
print('joint f,h eliminant',[(g if S.degree(g,l)<12 else S.degree(g,l),e)for g,e in fl],flush=True)
print('coincidence z=t gate:',S.factor(S.cancel(f.subs(t,z))),flush=True)
assert S.Poly(S.cancel(f.subs(l,Q(5,3))/(t**3*(3*t-5))),t).degree()==0
for a in [Q(-1),Q(5,3)]:
    print('rational old clock',a,'first-two:',S.factor(f.subs(l,a)),flush=True)
print('S-contained early factors',[(fs.as_expr() if sum(deg(fs))<=4 else deg(fs),e)
         for fs,e in strip(num(l**3*(6*l*l-15*l+10)*(G(t)-G(l)*B)-G(l)*A))])

# Use exact rational coefficient polynomials and prime places of each irreducible base.
F=S.Poly(f,t)
W=S.Poly(h,t)
P48=next(S.Poly(g,l,domain=S.ZZ)for g,e in fl if S.degree(g,l)==48)
col9=S.Poly(S.numer(S.cancel(f.subs(t,z)/(l**3*(3*l-5)))),l)
F4=S.Poly(F.as_expr().subs(l,-1),t).clear_denoms()[1].primitive()[1]
assert col9.degree()==9 and P48.is_irreducible and col9.is_irreducible and F4.is_irreducible
def red(q,p):
    if hasattr(q,'q'):
        return int(q.p)%p*pow(int(q.q),-1,p)%p
    if isinstance(q,int):return q%p
    q=S.Rational(q)
    return int(q.p)%p*pow(int(q.q),-1,p)%p
def gp(y,p):
    y=int(y)%p
    return (132*y**5-330*y**4+300*y**3-120*y*y+20*y-1)*pow(132,-1,p)%p
def hp(y,p):
    y=int(y)%p
    return (42*y**4-84*y**3+56*y*y-14*y+1)*pow(42,-1,p)%p
def zp(x,p):
    return -2*x*(x+1)*pow((x-3)*(3*x-1)%p,-1,p)%p
def nv(x,p):
    return x**4*(5-3*x)*pow((5*x-3)%p,-1,p)%p
def mp(x,c,p):
    return (pow(x,c+1,p)-nv(x,p))*pow(c+1,-1,p)%p
def poly(co,p):
    return S.Poly.from_list(co,Y,modulus=p)
def line(s,p):
    return poly([1,-s],p)
def base_roots(P,p):
    vr=S.Poly(P.as_expr(),P.gens[0],modulus=p)
    if P.degree()!=vr.degree():return []
    return [x for x in range(p)if vr.eval(x)==0 and vr.diff().eval(x)]
def tpoly(poly_,x,p):
    return poly([red(q.subs(l,x),p)for q in poly_.all_coeffs()],p)
def cert(p,x,y,which):
    assert x%p not in [0,1,3] and y%p not in [0,1,x]
    zz=zp(x,p)
    ff=gp(x,p);gg=gp(y,p)
    if not ff or not gg:return
    dd=(hp(x,p)*pow(ff,-1,p)-hp(y,p)*pow(gg,-1,p))%p
    if not dd:return
    eps=(y-x)*pow(dd,-1,p)%p
    if not eps:return
    tau=(x+eps*hp(x,p)*pow(ff,-1,p))%p
    N=line(tau,p)*poly([red(q,p)for q in S.Poly(G(Y),Y).all_coeffs()],p)+eps*poly([red(q,p)for q in S.Poly(H(Y),Y).all_coeffs()],p)
    if not N.eval(0) or not N.eval(1) or N.gcd(N.diff()).degree():return
    assert N.eval(x)==0 and N.eval(y)==0
    if which=='zero':
        assert zz==0
        pol1=pol2=N
    else:
        assert N.eval(zz)==0
        pol1=N.exquo(line(zz,p))
        pol2=pol1*line(0,p)*line(1,p)
    m1,m2,m3,m4=[mp(x,k,p)for k in (1,2,3,4)]
    A0=(m4-zz*m3)%p
    A1=(zz*m2-m3)%p
    A2=(m2-zz*m1)%p
    Den=poly([A2,A1],p)
    Num=poly([-A1,-A0],p)
    pp=poly([0],p)
    d=pol2.degree()
    for k,c in enumerate(pol2.all_coeffs()):
        pp=(pp+int(c)*(Num**(d-k))*(Den**k)).rem(pol1)
    u=(x+1)*pow(4,-1,p)%p
    uval=int(N.eval(u))%p
    res=int(pol1.resultant(pp))%p
    if not res or (which!='zero' and not uval):return
    return (p,x,y,zz,res,uval)
p=101
assert 45 in base_roots(P48,p)
a,b=tpoly(F,45,p),tpoly(W,45,p)
assert (a.degree(),b.degree())==(4,4)
assert a.gcd(b)==line(99,p)
assert 2 in base_roots(col9,p) and zp(2,p)==63
assert tpoly(F,2,p).eval(63)==0
assert 70 in base_roots(F4,p)
assert zp(45,p) not in (45,99,0,1)
res=(cert(p,45,99,'distinct'),cert(p,2,63,'second'),cert(p,100,70,'zero'))
assert res==((101,45,99,18,69,21),(101,2,63,63,76,20),(101,100,70,0,69,83))
print('original guarded characteristic-zero exclusions via exact place units',res)
S0=(Y*(Y-1))**2
Q0=Y*(Y-1)*(Y-Q(1,2))*(Y-l)
J=lambda p,z:S.integrate(p,(Y,0,z))
assert S.expand(J(S0,1)*J(Q0,l)-J(Q0,1)*J(S0,l))==0
