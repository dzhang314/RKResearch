"""Exact projection and original through-twelve checks; SymPy and python-flint."""
import hashlib
import sympy as S
import flint

r,s,y,t = S.symbols('r s y t')
P = (6*r*r-4*r-4)*s*s+(-18*r**3+29*r*r-14*r+5)*s+18*r**3-33*r*r+15*r
Q0 = 6*r*r-15*r+10
R = r**3*Q0
H = y*(y-1)*(y-r)
D = (4-2*r)*y*y-3*y+r
M = y**3*(6*y*y-15*y+10)
A,B,C = H*D,H*(y-S.Rational(1,2))*(y-s),-M+30*(s-r)/(r-1)*H*(y-S.Rational(1,2))
J = [S.integrate(S.expand(e),y) for e in (A,B,C)]
L = [S.factor(((r-y)*f.subs(y,1)+(y-1)*f.subs(y,r)/R)/(r-1)) for f in J]
def fpart(q):
    return S.fraction(S.factor(S.cancel(q)))[0]
def prim(q,*vs):
    return S.Poly(q,*vs).clear_denoms(convert=True)[1].primitive()[1].as_expr()
def monic(q):
    return S.Poly(q,r).monic()
def F(z):
    return z*(132*z**5-330*z**4+300*z**3-120*z*z+20*z-1)

jB = J[1].subs(y,s)
lB = L[1].subs(y,s)
sing = S.gcd(S.resultant(P,fpart(jB/s**2),s),S.resultant(P,fpart(lB),s))
assert monic(sing) == monic(r**2*(r-1)*(2*r-3)*(6*r-5)*(9*r*r-23*r+15))
assert S.factor(P.subs(r,S.Rational(5,6))) == -s*(57*s-55)/18
assert S.factor(P.subs(r,S.Rational(3,2))) == (s-2)*(7*s-9)/2
assert lB.subs({r:S.Rational(5,6),s:S.Rational(55,57)}) != 0

# The scalar B-input has zero tap at 9. Use its projective equation
# also at 10, without presuming L_B(x) or an affine marker value is nonzero.
va = A.subs(y,s)
vc = C.subs(y,s)+jB/lB
cut = (J[2]*L[1]-J[1]*L[2])*va-(J[0]*L[1]-J[1]*L[0])*vc
un,ud = S.fraction(S.factor(cut/(y*y*(y-1)*(y-r))))
cubic = next(a for a,e in S.factor_list(un)[1] if S.degree(a,y)==3)
assert S.factor(un/(s*(s-1)*(r-s)*cubic)).is_Rational
K2,rem = S.div(cubic,y-s,y)
assert S.fraction(S.factor(rem/P))[1] == 1
assert [S.degree(K2,i) for i in (r,s,y)] == [7,5,2]
# At the singular rational ninth row one quadratic factor is a forbidden
# earlier clock; recompute it from the nonsingular A equation.
sub = {r:S.Rational(3,2),s:2}
qs,ls = [[S.factor(f.subs(sub)) for f in vs] for vs in (J,L)]
w0 = qs[0].subs(y,2)/ls[0].subs(y,2)
u0,v0 = va.subs(sub),C.subs(sub).subs(y,2)+w0
c0 = (qs[2]*ls[1]-qs[1]*ls[2])*u0-(qs[0]*ls[1]-qs[1]*ls[0])*v0
assert S.factor(c0/(y*y*(y-1)*(y-sub[r])*(y-2))+(y-1)*(14*y-27)/96) == 0

ker = ((r-1)*R*L[1]*F(t*y)-J[1]*((r-y)*R*F(t)+(y-1)*F(r*t)))/t
num,den = S.fraction(S.factor(ker/(y*(y-1)*(y-r))))
assert den.is_Rational
f1 = prim(num.subs(y,s),r,s,t)
q,rem = S.div(num-num.subs(y,s),y-s,y)
assert rem == 0
g1 = prim(q,r,s,y,t)
def mp(q,ctx):
    return ctx.from_dict({ex:int(c) for ex,c in S.Poly(q,r,s,y,t).terms()})
ctx = flint.fmpz_mpoly_ctx.get(('r','s','x','t'),'lex')
f,g,k,p0 = [mp(v,ctx) for v in (f1,g1,K2,P)]
ut = f.resultant(g,'t')
dt,ft = ut.factor()
rt = next(h for h,e in ft if h.degrees()[0]>3)
vr = ctx.gens()[0]
assert rt.degrees() == (30,20,15,0) and ut == dt*rt*vr**20*(vr-1)**10
ux = k.resultant(rt,'x')
dx,fx = ux.factor()
assert len(fx)==1 and fx[0][1]==1
rx = fx[0][0]
assert rx.degrees()==(165,115,0,0)
ur = p0.resultant(rx,'s')
dr,fr = ur.factor()
u228 = next(h for h,e in fr if h.degrees()[0]==228 and e==1)
u12 = next(h for h,e in fr if h.degrees()[0]==12 and e==5)
assert ur == dr*u228*u12**5*(2*vr-3)**25*(6*vr-5)**30*(9*vr*vr-23*vr+15)**25*(3*vr*vr-2*vr-2)**30*(vr-1)**52*vr**90
data = ''.join(f'{ex[0]}:{co}\n' for ex,co in u228.terms())
assert hashlib.sha256(data.encode()).hexdigest()=='7b5cd02e341ea3f4348ad940af77bacff8465bafdc9bce0070f3f24c44cb9893'
u = S.Poly.from_dict({(int(k[0]),):int(z) for k,z in u228.terms()},r)
assert len(u.intervals(sqf=True)) == 60
print('Exact primitive degree-228 factor matched; it has 60 distinct real roots.')

def coeffs(v,d):
    a = [0]*(d+1)
    for k,z in v.terms():
        a[int(k[0])] = int(z)
    return a
factors = {'a':[-3,2],'b':[-5,6],'c':[-2,-2,3],
    'd':coeffs(u12,12),'e':coeffs(u228,228)}
places = [
    ('a',109,56,{2:{72:0},48:{7:0,39:0}}),
    ('b',107,90,{31:{7:0,62:0}}),
    ('c',113,65,{56:{99:0,103:0}}),
    ('d',101,9,{4:{75:0,86:0},63:{33:0,43:0}}),
    ('e',101,29,{20:{38:0,94:0},72:{35:1,97:0}}),
]
def split(a):
    _,ff = a.factor()
    assert all(g.degree()==1 and e==1 for g,e in ff)
    return sorted(int(-g[0]/g[1]) for g,e in ff)
def interpolate(Y,nodes,values,inv):
    out=Y*0
    for j,x in enumerate(nodes):
        p=Y*0+1
        for v in nodes:
            if x!=v: p = p*(Y-v)*inv(x-v)
        out += values[j]*p
    return out

for tag,prime,rr,want in places:
    pp = flint.nmod_poly(factors[tag],prime)
    assert pp.degree()==len(factors[tag])-1 and not pp(rr) and pp.derivative()(rr)
    Y = flint.nmod_poly([0,1],prime)
    def inv(q):
        return pow(int(q),-1,prime)
    def FT(x,v):
        return flint.nmod_poly([v*a*pow(x,i+1,prime) for i,a in enumerate([-1,20,-120,300,-330,132])],prime)
    RR = rr**3*(6*rr**2-15*rr+10) % prime
    pq = (6*rr**2-4*rr-4)*Y**2+(-18*rr**3+29*rr**2-14*rr+5)*Y+18*rr**3-33*rr**2+15*rr
    assert pq.degree()==(1 if tag=='c' else 2)
    sr = split(pq)
    if tag=='b': sr.remove(0) # The exact rational factor s=0 was already excluded.
    assert set(sr) == set(want)
    HH=Y*(Y-1)*(Y-rr)
    DD=(4-2*rr)*Y**2-3*Y+rr
    MM=Y**3*(6*Y**2-15*Y+10)
    for ss in sr:
        assert ss not in (0,1,rr) and DD(ss)
        a,b,c=HH*DD,HH*(Y-inv(2))*(Y-ss),-MM+30*(ss-rr)*inv(rr-1)*HH*(Y-inv(2))
        j=[q.integral() for q in (a,b,c)]
        l=[((rr-Y)*q(1)+(Y-1)*q(rr)*inv(RR))*inv(rr-1) for q in j]
        i=0 if l[0](ss) else 1
        ww=int(j[i](ss))*inv(l[i](ss)) % prime
        assert all(q(ss)==ww*e(ss) for q,e in zip(j,l))
        va,vc=int(a(ss)),(int(c(ss))+ww)%prime
        qt=(j[2]*l[1]-j[1]*l[2])*va-(j[0]*l[1]-j[1]*l[0])*vc
        qt,z=divmod(qt,Y**2*(Y-1)*(Y-rr)*(Y-ss))
        assert not z and qt.degree()==2
        xr=split(qt)
        if tag=='a' and ss==2: xr.remove(1) # The exact rational factor x-1.
        assert set(xr)==set(want[ss])
        nine=FT(ss,(rr-1)*RR)-FT(1,ww*(rr-ss)*RR)-FT(rr,ww*(ss-1))
        assert nine.degree()==5
        for xx in xr:
            assert xx not in (0,1,rr,ss)
            def gate(ll,jj):
                return FT(xx,ll*(rr-1)*RR)-FT(1,jj*(rr-xx)*RR)-FT(rr,jj*(xx-1))
            tenB=gate(int(l[1](xx)),int(j[1](xx)))
            tenE=gate(int(va*l[2](xx)-vc*l[0](xx)),int(va*j[2](xx)-vc*j[0](xx)))
            g0=nine.gcd(tenB)
            g=g0.gcd(tenE)
            assert g.degree()==want[ss][xx]
            if tag=='e': assert g0.degree()==g.degree()
            if not g.degree(): continue
            tt=-int(g[0])*inv(g[1])%prime
            assert (prime,rr,ss,xx,tt,ww)==(101,29,72,35,16,71)
            O=(rr-Y)*RR*F(tt)+(Y-1)*F(rr*tt)
            Z=(rr-1)*RR*F(Y*tt)
            assert O.degree()==1
            pole=-int(O[0])*inv(O[1])%prime
            assert pole==6 and Z(pole)
            def we(q): return int(Z(q))*inv(O(q))%prime
            wx=we(xx)
            assert wx==80 and l[1](ss) and l[1](xx) and b(xx)
            k=[-vc*int(b(xx)),vc*int(a(xx))-va*(int(c(xx))+wx),va*int(b(xx))]
            def dot(v): return sum((z*i for z,i in zip(v,k)),Y*0)
            jk,lk,pk=map(dot,(j,l,[a,b,c]))
            assert int(lk(pole))==15
            hull=Y*(Y-1)*(Y-rr)*(Y-ss)*(Y-xx)
            q11,z=divmod(jk*O-Z*lk,hull)
            assert not z and list(map(int,q11.coeffs()))==[83,84,66]
            assert int(q11.resultant(pk*O+k[2]*Z))==12
            assert split(q11)==[68,96]
            jf=F(tt*Y).integral()
            for v,d0 in ((68,55),(96,81)):
                anchors=[0,1,rr,ss,xx,v]
                n=Y*0+1
                for h in anchors:n*=Y-h
                j0=n.integral()
                rows=[[we(h),h*we(h),h*h*we(h),int(jf(h)),int(j0(h))] for h in anchors[1:]]
                assert int(flint.nmod_mat(rows,prime).det())==d0
print('Every small algebraic/rational fibre fails. At the degree-228 place (101,29) only (s,x,t)=(72,35,16) survives.')
print('The marker is nonconstant and coprime to F. Both eleventh-clock residues give full F7 evaluations, with determinants 55 and 81.')
