"""Quiet eight, both equal-clock mixed orientations; default retains the raw11 replay."""
import argparse
from functools import reduce
from math import factorial
from sympy.polys.densetools import dup_eval
from sympy.polys.euclidtools import dup_resultant
from sympy import *
from sympy.polys.rings import ring

Y,s,p,a,m=symbols("Y s p a m")
D=132*Y**5-330*Y**4+300*Y**3-120*Y**2+20*Y-1
B=42*Y**4-84*Y**3+56*Y**2-14*Y+1
J=Y**2-s*Y+p
def coeff(f):
 r=Poly(rem(f,J,Y),Y)
 return Matrix((r.nth(0),r.nth(1)))
d,e,t=coeff(D),coeff(B),coeff(Y*D)
L=Matrix.hstack(d,-e).det()
H=Matrix.hstack(t,-e).det()
K=Matrix.hstack(d,t).det()
sub={s:3*a/(2*(2-m)),p:a*a*m/(2*(2-m))}
S=Poly((L*Y-H)*D+K*B,Y)
Q4=S.exquo(Poly(J,Y))
Q3=Q4.quo(Poly(Y-a,Y))
assert Q3.degree()==3
vs=[cancel(Q3.nth(j).subs(sub)) for j in range(4)]
dm=lcm([denom(v) for v in vs])
express=[cancel(v*dm) for v in vs]
R,ar,mr=ring("a,m",QQ)
rs=[R.from_expr(v) for v in express]
com=reduce(lambda x,y:x.gcd(y),rs)
r0,r1,r2,dr=[v.exquo(com) for v in rs]
U=Poly(numer(cancel(Q4.eval(a).subs(sub))),a,m).primitive()[1]
assert U.degree_list()==(12,4) and U.is_irreducible

X,s1,s2,s3,c,g=symbols("X s1 s2 s3 c g")
rc1=s1-X
rc2=s2-X*rc1
ccub=X**3-s1*X**2+s2*X-s3

SELECTORS={
    "raw11": g*(c*c-2*a*m*c+a*a*m)+a*c*c*(m-1),
    "living11": (4*(m-2)*c**3+((9-4*m)*g+a*(m+5))*c*c
                 -(a*(2*m+6)*g+2*m*a*a)*c+3*m*a*a*g),
}
# Common positive scale converts the four Cramer coefficients to ZZ without
# changing the primitive norm, because all terms have the same total degree.
Ri,az,mz=ring("a,m",ZZ)
global_clear=lcm([v.denominator for e0 in (r0,r1,r2,dr) for v in e0.values()])
R0,R1,R2,DD=(Ri.from_expr(q.as_expr()*global_clear) for q in (r0,r1,r2,dr))

def rank_three_norm(which):
    sel=SELECTORS[which]
    form, left, sym=symmetrize(expand(sel*sel.xreplace({c:g,g:c})),[c,g],formal=True)
    assert left==0
    psi=form.xreplace(dict(zip([q for q,_ in sym],[rc1,rc2])))
    F=Poly(resultant(ccub,rem(psi,ccub,X),X),s1,s2,s3,a,m)
    pow_d=max(sum(idx[:3]) for idx,_ in F.terms())
    assert pow_d=={"raw11":6,"living11":8}[which]
    ps=[[q**j for j in range(1+d)]
        for q,d in zip([-R2,R1,-R0,DD],[*F.degree_list()[:3],pow_d])]
    parts={}
    for (i,j,k,l,n),coef in F.terms():
        assert coef.q==1
        key=(i,j,k)
        if key not in parts:parts[key]=Ri.zero
        parts[key][(l,n)]=int(coef)
    Z=Ri.zero
    for (i,j,k),p0 in parts.items():
        Z+=p0*ps[0][i]*ps[1][j]*ps[2][k]*ps[3][pow_d-i-j-k]
    return Poly(Z.as_expr(),a,m).primitive()[1]

def coeffs(f):
    return [list(map(int,Poly(x,m).all_coeffs())) for x in Poly(f.as_expr(),a).all_coeffs()]

def padded_res(n,u):
    d0,e0=len(n)-1,len(u)-1
    while n and n[0]==0:n=n[1:]
    while u and u[0]==0:u=u[1:]
    if not n or not u:return 0
    d,e=len(n)-1,len(u)-1
    if d<d0 and e<e0:return 0
    val=int(dup_resultant(n,u,ZZ))
    if d<d0:val*=(-1)**((d0-d)*e0)*u[0]**(d0-d)
    if e<e0:val*=n[0]**(e0-e)
    return val

def project(Norm,degree):
    # Exact padded a-resultant by interpolation to the proven degree bound.
    An,Nn=coeffs(U),coeffs(Norm)
    def spec(v):
        return padded_res([dup_eval(f,v,ZZ) for f in Nn],[dup_eval(f,v,ZZ) for f in An])
    base=3
    diff=[spec(base+i) for i in range(degree+1)]
    newton=[]
    for i in range(degree+1):
        c,r=divmod(diff[0],factorial(i))
        assert r==0
        newton.append(c)
        diff=[v-u for u,v in zip(diff,diff[1:])]
    packed=[]
    for i in range(degree,-1,-1):
        packed=[newton[i],*packed]
        for j in range(len(packed)-1):
            packed[j]-=(base+i)*packed[j+1]
    assert dup_eval(list(reversed(packed)),base+degree+1,ZZ)==spec(base+degree+1)
    return Poly.from_list(list(reversed(packed)),m).primitive()[1]

Lpoly=dr.as_expr()
sr=subresultants(U.as_expr(),Lpoly,a)
piv=Poly(sr[-1],m).primitive()[1]
small=[f for f,e in piv.factor_list()[1] if f.degree() in (4,8)]
assert [(f.degree(),f.LC()) for f in small]==[(4,88),(8,341138),(8,2637376)]
cases=[(113,15,29),(113,7,56),(101,17,100)]

def remove_pivot_factors(R20,Norm):
    # Exclude the rational-field components themselves, not merely bad residues.
    assert R20.monic()==prod(small).monic()
    for f,(pp,mm,aa) in zip(small,cases):
        ff=f.monic()
        def reduce_m(q):return Poly(q,m,domain=QQ).rem(ff).as_expr()
        def reduce_coeff(q):
            return Poly.from_dict({i:reduce_m(c) for i,c in Poly(q,a).terms()},a)
        line=next(r for q in reversed(sr) if not (r:=reduce_coeff(q)).is_zero)
        assert line.degree()==1
        ar0=reduce_m(-line.nth(0)*Poly(line.nth(1),m,domain=QQ).invert(ff).as_expr())
        for target in (U.as_expr(),Lpoly,Norm.as_expr()):
            val=0
            for c in Poly(target,a).all_coeffs():
                val=reduce_m(val*ar0+reduce_m(c))
            assert val==0
        assert int(f.LC())%pp and int(f.eval(mm))%pp==0
        xp=Poly(U.as_expr().subs(m,mm),a,modulus=pp)
        assert xp.degree()==12
        gp=xp.gcd(Poly(Norm.as_expr().subs(m,mm),a,modulus=pp)).monic()
        assert gp==Poly(a-aa,a,modulus=pp)


DATA={
    "raw11": ((66,30,1756,624), (168,96),360,240,6,[(137,[1,1,58,180]),(239,[9,69,162])],
              (113,36,57), (54,8,0), (21,93,107), (73,101), 37),
    "living11": ((82,38,2709,784), (208,128),448,288,8,[(137,[2,2,6,111,167]),(239,[9,134,145])],
                 (113,14,41), (13,86,19), (19,31,96), (74,111), 21),
}

def verify(which):
    profile, artifacts, qdeg, edeg, repeat, mods, point, cramer, roots, role, target=DATA[which]
    Norm=rank_three_norm(which)
    deg=Norm.degree(a)*U.degree(m)+U.degree(a)*Norm.degree(m)
    assert (Norm.degree(a),Norm.degree(m),len(Norm.terms()),deg)==profile
    R=project(Norm,deg)
    assert R.degree()==deg and len(R.terms())=={"raw11":457,"living11":577}[which]
    Q=R.exquo(Poly(m**artifacts[0]*(m-2)**artifacts[1],m)).primitive()[1]
    assert Q.degree()==qdeg and Q.eval(0)*Q.eval(1)*Q.eval(2)!=0
    pieces=Q.sqf_list()[1]
    assert [(f.degree(),e) for f,e in pieces]==[(edeg,1),(20,repeat)]
    E,R20=(f for f,_ in pieces)
    remove_pivot_factors(R20,Norm)

    # Exact irreducibility by incompatible subsets of modular factor degrees.
    degree_sets=[]
    for q0,expected in mods:
        red=Poly(E.as_expr(),m,modulus=q0)
        assert red.degree()==edeg
        degrees=sorted(f.degree() for f,e in red.factor_list()[1] for _ in range(e))
        assert degrees==expected
        possible={0}
        for d0 in degrees:
            possible|={d+d0 for d in possible}
        degree_sets.append(possible)
    assert degree_sets[0]&degree_sets[1]=={0,edeg}

    # Work at one actual good place of the irreducible m-field.
    pp,mm,aa=point
    assert E.LC()%pp and E.eval(mm)%pp==0
    Ap=Poly(U.as_expr().subs(m,mm),a,modulus=pp)
    assert Ap.degree()==12
    assert Ap.gcd(Poly(Norm.as_expr().subs(m,mm),a,modulus=pp)).monic()==Poly(a-aa,a,modulus=pp)
    def dv(x,y):return int(x)*pow(int(y),-1,pp)%pp
    def redd(v):
        x=Rational(v)
        return dv(x.p,x.q)
    ss,p0=dv(3*aa,2*(2-mm)),dv(aa*aa*mm,2*(2-mm))
    dl,hl,kl=(redd(e0.subs({s:ss,p:p0})) for e0 in (L,H,K))
    assert (dl,hl,kl)==cramer and dl and redd(dr.as_expr().subs({a:aa,m:mm}))
    Jp=Poly(Y*Y-ss*Y+p0,Y,modulus=pp)
    hull=Poly((dl*Y-hl)*D+kl*B,Y,modulus=pp).monic()
    cubic=hull.exquo(Jp*Poly(Y-aa,Y,modulus=pp))
    assert len(set(roots))==3 and cubic==Poly(prod(Y-q0 for q0 in roots),Y,modulus=pp)
    C3=cubic.compose(Poly(aa*Y,Y,modulus=pp)).monic()
    form=Poly(SELECTORS[which].subs({c:Y,a:1,m:mm}),g)
    assert form.degree()==1
    nom=Poly(-form.nth(0),Y,modulus=pp)
    den=Poly(form.nth(1),Y,modulus=pp)
    yy=Poly(Y,Y,modulus=pp)
    ddiff=nom*nom+nom*den*yy+den*den*yy*yy+C3.nth(2)*(nom*den+yy*den*den)+C3.nth(1)*den*den
    C=role[0]
    assert C3.gcd(ddiff).monic()==Poly(Y-C,Y,modulus=pp)
    G=dv(nom.eval(C),den.eval(C))
    assert G==role[1] and C3.eval(G)%pp==0 and (den.eval(C)*G-nom.eval(C))%pp==0
    assert G not in (0,1,mm,C)
    P=lambda z:((z-G)*(z*z-dv(3*z-mm,2*(2-mm))))%pp
    ell=lambda z:dv(z*(z-1)**2,4)
    M=lambda z:dv(z*z*(6*z*z-15*z+10),120)
    assert C not in (0,1,G,mm) and (P(0)*P(1)*P(C))%pp
    n=(-6*C*C+9*C-1+dv(1-dv(P(C),P(1)),1-C))%pp
    B0=(C-G)*(C-mm)
    T=dv(n,30*(1-C)*P(C))
    if which=="raw11":
        lam=-dv(B0*ell(C),(C-1)*M(C))
        D0=2*C-G-mm+dv(B0*(C-1)*(C-dv(1,2)),ell(C))
        q=dv(B0-dv(lam*n,30),D0+lam*(C-1))
        w=dv(dv(q,P(C))-T,M(C))
    else:
        lam=dv(30*B0,n)
        D0=2*C-G-mm+4*(mm-1)*(C-G)
        q=dv(B0*ell(C)+lam*(C-1)*M(C),D0+lam*(C-1))
        w=dv(T,q-M(C))
    r_d=dv(4,(1-C)*P(1))
    r_0=-dv(4,C*P(0))
    r_z=w+dv(4,C*(C-1)**2*P(C))
    r_1=120*T+r_d-dv(480*M(C),C*(C-1)**2*P(C))
    Dp=Poly(D,Y,modulus=pp)
    cert=int(r_1*Dp.eval(aa)+aa*r_d*Dp.diff().eval(aa)+r_z*Dp.eval(aa*C)+r_0*Dp.eval(0))%pp
    assert cert==target
    print("quiet eight",which,"equal closure",deg,list(artifacts),[4,8,8,edeg],
          cases,[pp,mm,aa,dl,C,G,cert])

def main():
    p=argparse.ArgumentParser(description=__doc__)
    modes=p.add_mutually_exclusive_group()
    modes.add_argument("--living11",action="store_true",help="replay the reverse physical orientation")
    modes.add_argument("--both",action="store_true",help="replay both physical orientations")
    opt=p.parse_args()
    if not opt.living11:verify("raw11")
    if opt.living11 or opt.both:verify("living11")

if __name__=="__main__":
    main()
