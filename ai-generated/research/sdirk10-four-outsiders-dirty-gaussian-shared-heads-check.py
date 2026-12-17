"""Complete r=1 with two dirty exterior pairs; three shared head cuts."""
from fractions import Fraction as Qf
from itertools import permutations
from pathlib import Path
from sys import argv
from sympy import Poly, QQ, Rational, cancel, expand, fraction, integrate, symbols

u,w,x,b,c=symbols("u w x b c")
P=lambda f,t=u:Poly(f,t,domain=QQ)
num=lambda f:fraction(cancel(f))[0]
k=lambda t:1+2*t-t*t
H=lambda t:-2+t+4*t*t-t**3
D=lambda t:4*t**3-12*t*t+3*t+2
G=lambda t:-k(t)*D(t)/(2*H(t))
Q=lambda c:252*c**5-630*c**4+560*c**3-210*c*c+30*c-1
Q4=lambda c:63*(2*c-1)**4-70*(2*c-1)**2+15
M=lambda h:(lambda U: integrate(U,x)-U)(
    H(h)*(2*x-1-x*x/2)+(3*h-2)*(x-1)*(x-1-h))
R=P(Poly(M(u).subs(x,(2+2*u)*c),c).resultant(Poly(Q4(c),c)))
B=P((u-1)*(u**5-9*u**4+14*u**3+16*u*u-6*u-4))

# Both initial heads contain both outsiders, and the endpoints are outside.
for a in (k(w)**2-1,num(2*k(w)*G(w/2)-1)):
    for key,g,s in (("STAR",(c+1)/5,P(1,c)),("AP2",(2-c)/3,P(c-Rational(1,2),c))):
        D0=P(num(a.subs(w,1/g-2)),c)
        assert D0.gcd(P(Q(c),c))==s
for sign in (-1,1):
    F=P(num(G(u)-Rational(sign,2)))
    assert F.gcd(B).degree()==F.gcd(R).degree()==0

# Outside endpoints, forward first three have two different Gauss reads.
gamma=1/(2*(1+u))
dd=Poly(Q(b)-Q(c),b).exquo(Poly(b-c,b)).as_expr()
guard=P(u*(u+1)*num(Q(gamma)))
def remove(F,G):
    while (r:=F.gcd(G)).degree()>0:
        F=F.exquo(r)
    return F
for key,z,n,B0 in (("STAR",4*gamma-c,20,P(u-1)),
                   ("AP",2*c-gamma,16,P(1))):
    V=P(Poly(Q(c),c).resultant(Poly(num(dd.subs(b,z)),c)))
    W=remove(V,guard)
    assert V.degree()==20 and W.degree()==n
    assert W.gcd(R).degree()==0 and W.gcd(B)==B0

# Both forward/reverse first-three contain both outsiders, Gaussian endpoints;
# the only nontrivial shared-head shape is AP/AP, both in the same order.
C=P(2*u**4+9*u*u-4)
R0=P(Poly(M(-u),x).resultant(Poly(Q4(x/2),x)))
assert C.gcd(P((u+2)*(4*u*u-u-2))).degree()==C.gcd(R0).degree()==0

# Exceptional u=1 in the outside-end forward STAR / reverse AP3 case.
src=Path(argv[1]).read_text()
cut=src.index('\nif "--three-distinct-outsiders-three-early-ap-regular-repeated-gauss-fourth" in argv[1:]:')
A={}
exec(compile(src[:cut],argv[1],"exec"),A)
A["place"](211,(55,82,106,130,157))
q,inv,ev=(A[k] for k in ("q","inv","ev"))
counts=[0,0]
products=[1,1]
for a in A["nodes"]:
    if a==inv(2):
        continue
    triple=(inv(4),a,q(1-a))
    _,_,_,U,m,_,_,h,d=A["three_frame"](triple,False)
    assert all(q(x*inv(4)) not in A["nodes"] for x in (1,3))
    B3=q(h(3)-1-U[1]-U[2]*d(3))
    D=q(B3*inv(6)-ev(m,3))
    assert D
    counts[0]+=1
    products[0]=q(products[0]*D)
    frames=A["fifth_rows"](triple,False,[3])
    assert len(frames)==3
    for _,_,values in frames:
        assert len(values)==1
        counts[1]+=1
        products[1]=q(products[1]*values[0])
assert counts==[4,12] and products==[103,105]
print("One dirty Gaussian, two dirty exterior pairs: exact head gcds and 4/12 units 103/105")

# Gaussian ends, one exterior in the literal original first three.
bank=A
bank["place"](1579,(403,772,790,808,1177))
q,inv,ev=(bank[k] for k in ("q","inv","ev"))
nodes=bank["nodes"]

one=(1,0,0)
gauss=[(Qf(1,2),a,b) for a,b in ((-1,0),(0,-1),(0,0),(0,1),(1,0))]
def lin(*terms):
    return tuple(sum(k*x[i] for k,x in terms) for i in range(3))

def at(v):
    basis=(1,q(nodes[4]-inv(2)),q(nodes[3]-inv(2)))
    return q(sum(Qf(c).numerator*inv(Qf(c).denominator)*b for c,b in zip(v,basis)))
assert list(map(at,gauss))==list(nodes)

def complement(g):
    return lin((1,one),(-1,g))

def mixed_exterior(g,d):
    return (lin((4,g),(-1,d)),lin((Qf(1,2),g),(Qf(1,2),d)),lin((2,d),(-1,g)))

def full_exterior(g,a):
    return (lin((2,one),(-4,g),(-1,a)),lin((2,a),(1,g),(-1,one)),
            lin((Qf(1,2),one),(Qf(-1,2),g),(Qf(1,2),a)))

def mixed_full_roles():
    for g,d in permutations(gauss,2):
        for i,a in enumerate(mixed_exterior(g,d)):
            if a in gauss:
                continue # literal equality, not a coincidence at the place
            for j,b in enumerate(full_exterior(g,a)):
                if b not in gauss and b!=a:
                    yield g,d,a,b,i,j

count=[[0]*3 for _ in range(3)]
repeat,fresh=1,1
for g,d,a,b,i,j in mixed_full_roles():
    gamma=at(g)
    y,z=at(complement(a)),at(complement(b))
    if j==2:
        y,z=z,y
    _,_,_,U,m,_,mesh,h,D=bank["three_frame"]((gamma,y,z),j!=0)
    r=q(h(1)-1-U[1]-U[2]*D(1))
    ee=[q(ev(m,x)) for x in mesh if x!=1]
    assert r and len(ee)==4 and all(ee)
    count[i][j]+=1
    repeat=q(repeat*r)
    for e in ee:
        fresh=q(fresh*e)
assert count==[[20,20,20],[16,12,16],[16,16,12]] and (repeat,fresh)==(820,1255)
print("One early exterior, both endpoints Gaussian: reverse fourth-read units")
print("Exact role counts (STAR, AP second, AP third):",count)
print("Repeated/fresh units:",sum(map(sum,count)),4*sum(map(sum,count)),
      "; products",repeat,fresh)

# Last chart: literal original first three all Gaussian.
place,q,inv=(bank[k] for k in ("place","q","inv"))

u,x,v,w=symbols("u x v w")
U0=2*x-1-x*x/2
H=-2+u+4*u*u-u**3
kap=1+2*u-u*u
T=expand((x-1)*(x-1-u)*(x-1-2*u))
U=expand(H*U0+(3*u-2)*(x-1)*(x-1-u))
U1,U2=(Poly(U,x).nth(i) for i in (1,2))
mu=lambda f:integrate(f,x)-f
Lh=1+(x-1)/kap
B=Lh-1-U1/H-2*U2*(x+Lh)/(3*H)
assert cancel(B.subs(x,1)-(u-2)*(4*u*u+u-2)/(3*H))==0
eta=-u**3*(u-2)*(u-1)**2/(3*kap*H**2)
assert cancel((mu(U)-B*U)/H-eta*T)==0

# A repeated dirty reverse fourth, theta has two unequal active dirty defects.
place(379,(75,143,190,237,305))
assert [i for i in range(379) if q(4*i*i+i-2)==0]==[301,362]
dirty=[]
for g in bank["nodes"]:
    if g==inv(2):
        continue
    for gap in (2,301,362):
        ab=[q(1-g*(1+j*gap)) for j in (1,2)]
        mesh=[q(s*inv(g)) for s in (*bank["nodes"],*ab)]
        assert len(set(mesh))==7
        rows=bank["fifth_rows"]((g,inv(2),q(1-g)),True,mesh,mesh[-2:])
        assert len(rows)==2 and all(len(vals)==7 for _,_,vals in rows)
        dirty.extend(t for _,_,vals in rows for t in vals)
total=bank["prod_nonzero"](dirty,168)
assert total==325

# A clean reverse fourth and fifth. U and Pf carry the paid H factor.
Pf=expand(x*U-U2*T)
assert Poly(Pf,x).degree()<=2
m,E,F=map(mu,(U,T,Pf))
ev=lambda f,r:expand(f.subs(x,r))
def clean_cross(Ev,Fv,Uv,Pv,Tv,Ew,Fw,mw):
    return Ev*(Fw*Uv-mw*Pv)-Fv*(Ew*Uv-mw*Tv)
C=expand(clean_cross(ev(E,v),ev(F,v),ev(U,v),ev(Pf,v),ev(T,v),
                     ev(E,w),ev(F,w),ev(m,w)))
assert (Poly(m,u).degree(),Poly(C,u).degree())==(3,8)
place(1579,(403,772,790,808,1177))
def red(f):
    return Poly.from_dict({k:q(c.p*inv(c.q)) for k,c in Poly(f,u,domain=QQ).terms()},
                          u,modulus=1579)
star,ap=[],[]
for g in bank["nodes"]:
    if g==inv(2):
        continue
    mesh=[q(t*inv(g)) for t in bank["nodes"]]
    for a in mesh:
        if a==1:
            continue
        star.append(int(red(ev(mu(U0),a)).nth(0))%1579)
        M=red(ev(m,a))
        for b in mesh:
            if b==a:
                continue
            R=red(C.subs({v:a,w:b}))
            assert (M.degree(),R.degree())==(3,8)
            ap.append(int(M.resultant(R))%1579)
p0,p1=(bank["prod_nonzero"](xs,n) for xs,n in ((star,16),(ap,64)))
assert (p0,p1)==(828,803)
print("Original first three Gaussian, one dirty Gaussian pool, both exterior pairs dirty")
print("Multiple active dirty defects at theta: p379, 168 fifth-read units,",total)
print("One active dirty defect at theta: p1579, 16 STAR / 64 AP units,",p0,p1)
# The clean fourth can repeat theta with g=0; then m(1)=0, hence AP B(1)=0.
place(379,(75,143,190,237,305))
fixed=[]
for g in bank["nodes"]:
    if g==inv(2):
        continue
    for gap in (2,301,362):
        for c in bank["nodes"]:
            if c==g:
                continue
            c0=C.subs({u:gap,v:1,w:q(c*inv(g))})
            fixed.append(q(c0.p*inv(c0.q)))
p2=bank["prod_nonzero"](fixed,48)
assert p2==372
print("Clean reverse fourth repeats theta: p379, 48 additional units,",p2)

def same_slot_gaussian_ratio_guards():
    # Both mixed AP heads with all weights active. Compare either common
    # center or the other common Gaussian defect with the actual alpha.
    t=symbols("t")
    kr=lambda w:1+2*w-w*w
    hr=lambda w:-2+w+4*w*w-w**3
    dr=lambda w:4*w**3-12*w*w+3*w+2
    gr=lambda w:-kr(w)*dr(w)/(2*hr(w))
    gauss=63*t**4-70*t*t+15
    full,half=(Poly(g,t,domain=QQ) for g in (gauss,gauss.subs(t,2*t)))
    gap=num(gr(t)-gr(-t))
    ratio=dr(t)*hr(-t)-dr(-t)*hr(t)
    assert cancel(gap/(4*t))==t**6-28*t**4+21*t*t-4
    assert expand(ratio-4*t*(2*t**4+9*t*t-4))==0
    assert full.gcd(Poly(gap,t,domain=QQ)).degree()==0
    assert all(f.gcd(Poly(ratio,t,domain=QQ)).degree()==0 for f in (full,half))

def two_dirty_with_clean_pair():
    same_slot_gaussian_ratio_guards()
    t=symbols("t")
    # One exterior within the reverse first three, a later clean exterior.
    prime=10079
    place(prime,(613,2326,5040,7754,9467))
    P0=lambda f:Poly(f,t,modulus=prime)
    coeff=lambda f:Poly.from_list(list(reversed(f)),t,modulus=prime)
    J=lambda p:Poly.from_dict({(j+1,):int(c)*inv(j+1) for (j,),c in p.terms()},
                              t,modulus=prime)
    counts=[]
    fourth,fifth=[],[]
    for ap,slot in ((False,1),(True,1),(True,2)):
        n=0
        for clocks in A["early_frames"](ap,slot):
            _,old,_,U0,m0,_,mesh,*_=A["three_frame"](clocks,ap)
            Ut,mt=map(coeff,(U0,m0))
            Tt=P0(1)
            for j in old:
                Tt*=P0(t-j)
            Pt=P0(t)*Ut-Ut.nth(2)*Tt
            assert Pt.degree()<=2 and mt==J(Ut)-Ut
            Et,Ft=J(Tt)-Tt,J(Pt)-Pt
            for w0 in mesh:
                val=mt.eval(w0)
                ss=clean_cross(Et,Ft,Ut,Pt,Tt,Et.eval(w0),Ft.eval(w0),val)
                assert (mt.degree(),ss.degree())==(3,6)
                fourth.append(q(val))
                fifth.append(q(mt.resultant(ss)))
            n+=1
        counts.append(n)
    assert counts==[20,16,16]
    p0,p1=(A["prod_nonzero"](xs,260) for xs in (fourth,fifth))
    assert (p0,p1)==(8931,3224)
    print("Two weighted-dirty Gaussian pools, a clean exterior pair")
    print("All-active opposite AP quartics; 52 shared clean-fourth/fifth frames")
    print("p10079, 260 Gaussian fourth / 260 full (3,6) fifth units:",p0,p1)

if "--two-dirty-one-clean-pair" in argv[2:]:
    two_dirty_with_clean_pair()

def two_dirty_gaussian_endpoints():
    same_slot_gaussian_ratio_guards()
    place(1579,(403,772,790,808,1177))
    qe,ie,ee=(A[k] for k in ("q","inv","ev"))

    def mixed_read(g,d,a,i,other):
        gamma=at(g)
        y,z=(at(a),at(d)) if i!=2 else (at(d),at(a))
        _,_,gg,U0,m0,_,mesh,h0,D0=A["three_frame"]((gamma,y,z),i!=0)
        assert all(qe(ee(m0,x0)) for x0 in mesh)
        v0=qe(at(other)*ie(gamma))
        return gg[1 if i!=2 else 2],qe(ee(m0,v0)),qe(h0(v0)-1-U0[1]-U0[2]*D0(v0))

    mf0,mm=[],[]
    for g,d,a,b,i,j in mixed_full_roles():
        ga,mf,bf=mixed_read(g,d,a,i,b)
        yz=(at(complement(a)),at(complement(b)))
        if j==2:
            yz=yz[::-1]
        _,_,gg,*_=A["three_frame"]((at(g),*yz),j!=0)
        ra,rb=(gg[1],gg[2]) if j!=2 else (gg[2],gg[1])
        mf0.append(qe(bf*ga*rb-mf*ra))

    mid=gauss[2]
    count=[[0]*3 for _ in range(3)]
    for g in gauss:
        for d in (tuple(z for z in gauss if z!=g) if g==mid else (complement(g),)):
            dr=complement(d) if g==mid else d
            for i,a in enumerate(mixed_exterior(g,d)):
                if a in gauss:
                    continue
                for j,rb in enumerate(mixed_exterior(g,dr)):
                    b=complement(rb)
                    if b in gauss or b==a:
                        continue
                    ga,mf,bf=mixed_read(g,d,a,i,b)
                    gr,mr,br=mixed_read(g,dr,rb,j,complement(a))
                    mm.append(qe(mf*mr-bf*br*ga*gr))
                    count[i][j]+=1
    assert count==[[8,4,8],[4,0,4],[8,4,4]]
    p0,p1=(A["prod_nonzero"](r,n) for r,n in ((mm,44),(mf0,148)))
    assert (p0,p1)==(928,804)

    # Both heads read both exteriors: actual AP/AP gap quadratic in u².
    place(211,(55,82,106,130,157))
    us=[j for j in range(211) if qe(2*j**4+9*j*j-4)==0]
    assert us==[62,104,107,149]
    f0=[]
    for u0 in us:
        g=ie(2)
        clocks=(g,qe(g*(1+u0)),qe(g*(1+2*u0)))
        assert len(set(clocks))==3 and all(z not in A["nodes"] for z in clocks[1:])
        ff=A["fifth_rows"](clocks,True)
        assert len(ff)==4 and all(len(rs)==5 for _,_,rs in ff)
        f0.extend(t0 for _,_,rs in ff for t0 in rs)
    p2=A["prod_nonzero"](f0,80)
    assert p2==64
    print("Both dirty exterior pairs, two dirty Gaussian labels, Gaussian endpoints")
    print("p1579 mixed/mixed 44 / mixed/full 148 units:",p0,p1)
    print("p211 full/full 80 actual fifth-row units:",p2)

if "--both-dirty-gaussian-ends" in argv[2:]:
    two_dirty_gaussian_endpoints()


def ap_head_polynomials(t,Z):
    H0=-2+t+4*t*t-t**3
    U0=2*Z-1-Z*Z/2
    HU=expand(H0*U0+(3*t-2)*(Z-1)*(Z-1-t))
    return H0,U0,HU


def coefficient_poly(f,t,prime):
    return Poly.from_dict({i:int(c.p)*pow(int(c.q),-1,prime)%prime
                           for i,c in Poly(f,t,domain=QQ).terms()},
                          t,modulus=prime)


def ap_clean_fourth_fifth_units(prime,t,H0,Z,MH,cases,degree):
    red=lambda f:coefficient_poly(f,t,prime)
    results=[[],[]]
    for v,fifth_roles in cases:
        primary=red(MH.subs(Z,v))
        assert primary.degree()==degree
        O=primary.monic()

        class Cell:
            def __init__(self,f):
                self.f=(f.f if isinstance(f,Cell) else
                        f if isinstance(f,Poly) else red(f)).rem(O)

            def __add__(self,b):
                return Cell(self.f+Cell(b).f)

            __radd__=__add__

            def __neg__(self):
                return Cell(-self.f)

            def __sub__(self,b):
                return self+-Cell(b)

            def __rsub__(self,b):
                return Cell(b)+-self

            def __mul__(self,b):
                return Cell(self.f*Cell(b).f)

            __rmul__=__mul__

            def __pow__(self,n):
                return Cell(self.f**n)

            def __truediv__(self,b):
                den=Cell(b).f
                assert den.gcd(O).degree()==0
                return Cell(self.f*den.invert(O))

            def __rtruediv__(self,b):
                return Cell(b)/self

        def ev0(fs,w):
            out=Cell(0)
            for c in reversed(fs):
                out=out*w+c
            return out

        def mu0(fs,w):
            w=Cell(w)
            return sum(c*(w**(i+1)/(i+1)-w**i) for i,c in enumerate(fs))

        def fit(xs,fs):
            out=[Cell(0) for _ in range(3)]
            for i,l in enumerate(xs):
                a,b=[z for j,z in enumerate(xs) if i!=j]
                d=fs[i]/((l-a)*(l-b))
                out=[out[0]+d*a*b,out[1]-d*(a+b),out[2]+d]
            return out

        uu=Cell(t)
        kk=1+2*uu-uu**2
        HH=Cell(H0)
        cc=(3*uu-2)/HH
        y,z=1+uu,1+2*uu
        g0,g1,g2=Cell(1)/2,kk/2,-kk*(4*uu**3-12*uu**2+3*uu+2)/(2*HH)
        tap3=2*uu*cc
        U=[-1+cc*y,2-cc*(1+y),-g0+cc]
        old=(Cell(1),y,z)
        gs=(g0,g1,g2)
        pe=fit(old,[c/d for c,d in zip(
            (Cell(3)/4,y-1+y**3-y**4/4,z-1-tap3+tap3*y**3+z**3-z**4/4),gs)])
        pf=fit(old,[c/d for c,d in zip(
            (g0,(y-1)*g0+y*g1,(z-1-tap3)*g0+tap3*y*g1+z*g2),gs)])
        T=[-y*z,y*z+y+z,-1-y-z,Cell(1)]
        Se=[-n for n in T[:3]]
        Sf=[-U[2]*T[0],U[0]-U[2]*T[1],U[1]-U[2]*T[2]]
        h=lambda w:1+(w-1)/kk
        D=lambda w:2*(w+h(w))/3
        B=lambda w:h(w)-1-U[1]-U[2]*D(w)
        Ce=lambda w:Se[1]+Se[2]*D(w)-ev0(pe,w)
        Cf=lambda w:Sf[1]+Sf[2]*D(w)+w-ev0(pf,w)
        E0=lambda w:-mu0(T,w)
        F0=lambda w:mu0(Sf,w)
        v=Cell(v)
        V=ev0(U,v)
        iv=1/V
        for w,is_dirty in fifth_roles:
            w=Cell(w)
            b=ev0(U,w) if is_dirty else Cell(0)
            tap=(mu0(U,w)-B(w)*b)*iv
            E=E0(w)+b*Ce(w)+tap*ev0(T,v)
            F=F0(w)+b*Cf(w)+tap*(-v*V+U[2]*ev0(T,v))
            C=E0(v)*F-F0(v)*E
            assert C.f.gcd(O).degree()==0
            results[is_dirty].append(q(O.resultant(C.f)))
    return results


def nonquadratic_gaussian_endpoints():
    # First true reverse clean read, with a mixed three-row head.
    place(1579,(403,772,790,808,1177))
    qe,ev0=(A[k] for k in ("q","ev"))
    products=[]
    for arithmetic,slot,n in ((False,1,100),(True,1,80),(True,2,80)):
        vv=[]
        for frame in A["early_frames"](arithmetic,slot):
            _,_,_,_,m0,_,mesh,*_=A["three_frame"](frame,arithmetic)
            rr=A["mu"](m0)
            vv.extend(qe(ev0(rr,s0)) for s0 in mesh)
        products.append(A["prod_nonzero"](vv,n))
    assert products==[744,857,1153]

    # Full reverse head: both the actual fourth and the first clean are Gauss.
    place(211,(55,82,106,130,157))
    gi=A["inv"]
    t,Z=symbols("tau Z")
    H0,U0,HU=ap_head_polynomials(t,Z)
    mu0=lambda f:integrate(f,Z)-f
    STAR=mu0(mu0(U0))
    M0=mu0(HU)
    R0=mu0(M0)
    Q0=mu0(Z*HU)
    def red(f):
        return Poly.from_dict({i:qe(c.p*gi(c.q)) for i,c in Poly(f,t,domain=QQ).terms()},
                              t,modulus=211)
    vv,rr=[],[]
    for gamma in A["nodes"]:
        for s in A["nodes"]:
            ss=qe(s*gi(gamma))
            vv.append(qe(red(STAR.subs(Z,ss)).nth(0)))
            P=red(R0.subs(Z,ss))
            Q,M=(red(f.subs(Z,ss)) for f in (Q0,M0))
            for w in A["nodes"]:
                if w==gamma:
                    continue
                Q1=Q-qe(w*gi(gamma))*M
                assert (P.degree(),Q1.degree())==(3,3)
                rr.append(qe(P.resultant(Q1)))
    p0,p1=(A["prod_nonzero"](a,n) for a,n in ((vv,25),(rr,100)))
    assert (p0,p1)==(15,191)
    print("Nonquadratic four-outsider chart, Gaussian diagonal: first reverse clean")
    print("p1579 mixed 100/80/80 R units:",*products)
    print("p211 full: 25 STAR units / 100 AP full (3,3) resultants:",p0,p1)


if "--nonquadratic-gaussian-ends" in argv[2:]:
    nonquadratic_gaussian_endpoints()


def quadratic_gaussian_endpoints():
    # A dirty reverse fourth forces AP lost degree; replay the original fifth.
    place(211,(55,82,106,130,157))
    fwd=[]
    for gamma in A["nodes"]:
        if gamma==inv(2):
            continue
        for gap in (1,2):
            other=(q(1-gamma*(1+gap)),q(1-gamma*(1+2*gap)))
            mesh=[q(c*inv(gamma)) for c in (*A["nodes"],*other)]
            assert len(set(mesh))==7
            ff=A["fifth_rows"]((gamma,inv(2),q(1-gamma)),True,mesh,mesh)
            assert len(ff)==4 and all(len(r)==7 for _,_,r in ff)
            fwd.extend(t for _,_,row in ff for t in row)
    p0=A["prod_nonzero"](fwd,224)
    assert p0==146

    # A clean reverse fourth, then either clean or dirty at an actual Gauss node.
    prime=2617
    place(prime,(41,1098,1309,1520,2577))
    t,Z=symbols("tau Z")
    H0,U0,UH=ap_head_polynomials(t,Z)
    ST=integrate(U0,Z)-U0
    MH=integrate(UH,Z)-UH

    star=[]
    cases=[]
    for gamma in A["nodes"]:
        mesh=[q(c*inv(gamma)) for c in A["nodes"]]
        for v in mesh:
            star.append(q(coefficient_poly(ST.subs(Z,v),t,prime).nth(0)))
            cases.append((v,[(w,j) for w in mesh for j in (0,1)
                             if (j==0 and w!=v) or (j==1 and w!=1)]))
    results=ap_clean_fourth_fifth_units(prime,t,H0,Z,MH,cases,3)
    p1,p2,p3=(A["prod_nonzero"](a,n) for a,n in ((star,25),(results[0],100),(results[1],100)))
    assert (p1,p2,p3)==(257,793,1537)
    print("Quadratic four-outsider chart, Gaussian diagonal")
    print("Dirty reverse fourth: p211, 224 actual forward fifth-row units:",p0)
    print("Clean reverse fourth: p2617, 25 STAR / 100 clean fifth / 100 dirty fifth units:",p1,p2,p3)


if "--quadratic-gaussian-ends" in argv[2:]:
    quadratic_gaussian_endpoints()


def outside_early_head_checks():
    # The old outside full/full ratios leave only AP with the other outsider third.
    t=symbols("tau")
    K0=1+2*t-t*t
    H0=-2+t+4*t*t-t**3
    D0=4*t**3-12*t*t+3*t+2
    pos=t**3-3*t*t+1
    neg=2*t**5-10*t**4+11*t**3+6*t*t-3*t-2
    assert expand(-K0*D0-H0-4*t*(t-2)*pos)==0
    assert expand(-K0*D0+H0-2*neg)==0
    # t=2 is the exact first-departure contradiction; the remaining roots split.
    sums=[]
    for prime,roots,nodes,F,n in (
        (379,(31,111,240),(75,143,190,237,305),pos,60),
        (19031,(328,1900,6551,11711,17577),(5315,6448,9516,12584,13717),neg,100),
    ):
        place(prime,nodes)
        assert len(set(roots))==Poly(F,t).degree()
        assert all(q(F.subs(t,d))==0 for d in roots)
        reads=[]
        for gap in roots:
            gamma=inv(2*(1+gap))
            assert gamma not in A["nodes"] and q(1-gamma) not in A["nodes"]
            rows=A["fifth_rows"]((gamma,inv(2),q(1-gamma)),True)
            assert len(rows)==4 and all(len(r)==5 for _,_,r in rows)
            reads.extend(c for _,_,r in rows for c in r)
        sums.append(A["prod_nonzero"](reads,n))
    assert sums==[5,16930]

    place(1579,(403,772,790,808,1177))
    ev0=A["ev"]

    def fourth(gamma,y,z,ap):
        _,_,_,U,m,_,mesh,h,D=A["three_frame"]((gamma,y,z),ap)
        assert all(q(ev0(m,s)) for s in mesh)
        v=q((1-gamma)*inv(gamma))
        return q(h(v)-1-U[1]-U[2]*D(v)),q(ev0(m,v))

    cross=[[],[]]
    for ap in (False,True):
        for gamma,y,z in A["early_frames"](ap,0):
            if not ap and y>z:
                continue
            B,m=fourth(gamma,y,z,ap)
            _,_,g0,*_=A["three_frame"]((gamma,inv(2),q(1-gamma)),True)
            cross[ap].append(q(4*g0[2]*m-B))
    m0,m1=(A["prod_nonzero"](row,n) for row,n in zip(cross,(10,16)))
    assert (m0,m1)==(585,400)

    pair=[[],[]]
    for a in A["nodes"]:
        if a==inv(2):
            continue
        B,m=fourth(inv(4),a,q(1-a),False)
        pair[0].append(q(2*m-B))
        B,m=fourth(q(3*a-1),a,q(1-a),True)
        pair[1].append(q(4*m*m-B*B))
    x0,x1=(A["prod_nonzero"](row,4) for row in pair)
    assert (x0,x1)==(562,1333)
    print("Outside endpoints, actual early heads: full/full 60/100 fifth units",*sums)
    print("Outside endpoints, mixed/full 10/16 and mixed/mixed 4/4 units",m0,m1,x0,x1)


def nonquadratic_outside_endpoints():
    place(1579,(403,772,790,808,1177))
    rr=[[],[]]
    for ap in (False,True):
        for clock in A["early_frames"](ap,0):
            if not ap and clock[1]>clock[2]:
                continue
            _,_,_,_,m,_,mesh,*_=A["three_frame"](clock,ap)
            U=A["mu"](m)
            rr[ap].extend(q(A["ev"](U,s)) for s in mesh)
    r0,r1=(A["prod_nonzero"](r,n) for r,n in zip(rr,(50,80)))
    assert (r0,r1)==(701,150)

    prime=211
    place(prime,(55,82,106,130,157))
    t,Z=symbols("tau Z")
    _,U0,HU=ap_head_polynomials(t,Z)
    mu0=lambda f:integrate(f,Z)-f
    S=mu0(mu0(U0))
    M=mu0(HU)
    R=mu0(M)
    Q=mu0(Z*HU)
    red=lambda f:coefficient_poly(f,t,prime)
    out=[[],[],[]]
    for d in A["nodes"]:
        for c in A["nodes"]:
            gamma=q((1+d)*inv(5))
            s=q(c*inv(gamma))
            out[0].append(q(red(S.subs(Z,s)).nth(0)))
            gamma=q((2-d)*inv(3))
            s=q(c*inv(gamma))
            gap=q(inv(gamma)-2)
            out[1].append(q(red(R.subs({Z:s,t:gap})).nth(0)))
            if d==inv(2):
                continue
            s=2*c*(1+t)
            V=2*d*(1+t)
            P0=red(R.subs(Z,s))
            P1=red(Q.subs(Z,s)-V*M.subs(Z,s))
            assert (P0.degree(),P1.degree())==(7,7)
            out[2].append(q(P0.resultant(P1)))
    p0,p1,p2=(A["prod_nonzero"](r,n) for r,n in zip(out,(25,25,20)))
    assert (p0,p1,p2)==(21,133,109)
    print("Outside nonquadratic, mixed 50/80 units, full 25/25/20 units:",r0,r1,p0,p1,p2)


def quadratic_outside_endpoints():
    # The actual dirty fourth is handled by the already paid quarter-diagonal case,
    # or by the exact one-sixth affine-coordinate contradiction.
    prime=2617
    place(prime,(41,1098,1309,1520,2577))
    t,Z=symbols("tau Z")
    H0,U0,HU=ap_head_polynomials(t,Z)
    ST=integrate(U0,Z)-U0
    MH=integrate(HU,Z)-HU
    red=lambda f:coefficient_poly(f,t,prime)
    out=[[],[]]
    for d in A["nodes"]:
        for c in A["nodes"]:
            gamma=q((1+d)*inv(5))
            v=q(c*inv(gamma))
            out[0].append(q(red(ST.subs(Z,v)).nth(0)))
            gamma=q((2-d)*inv(3))
            v=q(c*inv(gamma))
            gap=q(inv(gamma)-2)
            out[1].append(q(red(MH.subs({Z:v,t:gap})).nth(0)))
    p0,p1=(A["prod_nonzero"](r,25) for r in out)
    assert (p0,p1)==(1941,1301)
    mid=inv(2)
    cases=[(2*c*(1+t),[(2*d*(1+t),j) for d in A["nodes"] for j in (0,1)
                       if (j==0 and d!=c) or (j==1 and d!=mid)])
           for c in A["nodes"]]
    ans=ap_clean_fourth_fifth_units(prime,t,H0,Z,MH,cases,6)
    p2,p3=(A["prod_nonzero"](r,20) for r in ans)
    assert (p2,p3)==(423,1325)
    print("Outside quadratic, clean fourth 25/25 and fifth 20/20 units:",p0,p1,p2,p3)


if "--outside-dirty-four-outsiders" in argv[2:]:
    outside_early_head_checks()
    nonquadratic_outside_endpoints()
    quadratic_outside_endpoints()
