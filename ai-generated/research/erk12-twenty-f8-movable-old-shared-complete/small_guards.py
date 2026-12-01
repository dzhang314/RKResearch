"""Exact small label guards; no use of approximate clock collisions."""
from math import prod
from flint import fmpz_poly,fmpq_poly as P,fmpq as QQ,nmod_poly
import sympy as S
from original_places import u
G5=fmpz_poly([-1,20,-120,300,-330,132])
J4=fmpz_poly([1, -18, 90, -165, 99])
J16=fmpz_poly([23509, -1000924, 19003326, -215005605, 1634825172, -8913231216, 36214274520, -112238272545, 268856036139, -500366262880, 722150038060, -800630805150, 669047314650, -407674410000, 170929440000, -44082720000, 5270760000])
J36=fmpz_poly([-189171, 16676373, -697270397, 18395881415, -343212905916, 4803286632393, -52094998421052, 444527396932545, -2976332862805086, 15110274773623263, -50674823292887139, 23328217868898896, 1136967561323186620, -10113307867566477957, 57440096321035554606, -254042673417942455628, 929831023942053216807, -2894653397191217640540, 7778119549605825442956, -18196210347920980276968, 37251747139648341642804, -66928495363223808891456, 105652023755944418790840, -146500726541493421638288, 178167463771093234330464, -189500688508307657199840, 175526063122981109050512, -140755774061030581560096, 96952934002746384891504, -56765065030989655150800, 27858674762155488034080, -11244771663015182371200, 3634678171807460989200, -904431340028079864000, 162631234514681856000, -18806666516890560000, 1050118434953280000])

def coeff(F,J):
 d=F.to_dict()
 m,n=F.degrees()
 return [P([QQ(d.get((i,j),0))for j in range(n+1)])%J for i in range(m+1)]

def saturate(pf,forb,J):
 zero=P()
 def trim(a):
    while a and not a[-1]:a.pop()
    return a
 def inv(a):
    z,b,_=a.xgcd(J)
    assert z.degree()==0
    return (b/z[0])%J
 def mon(a):
    if not a:return a
    t=inv(a[-1])
    return [(c*t)%J for c in a]
 def div(a,b):
    assert b and b[-1]==P([1])
    a=list(a);o=[zero]*max(0,(len(a)-len(b)+1))
    while len(a)>=len(b):
       i=len(a)-len(b)
       c=a[-1];o[i]=c
       for j,g in enumerate(b):a[i+j]=(a[i+j]-c*g)%J
       trim(a)
    return trim(o),a
 def gcd(a,b):
    a,b=mon(a),mon(b)
    while b:a,b=b,mon(div(a,b)[1])
    return a
 pf=trim(pf); cert=[]
 for tag,guard in forb:
    g=gcd(pf,trim(guard));d=0
    while len(g)>1:
       pf,r=div(pf,g);assert not r
       d+=len(g)-1
       g=gcd(pf,trim(guard))
    if d:cert.append((tag,d))
 return pf,cert


def verified_remainder(R,A,B):
    R=R//R.content()
    assert R.degree()==15840 and R.height_bits()==41403
    D=G5**540*J4**24*J16**6*J36**6
    U,rem=divmod(R,D)
    assert rem.is_zero() and U.degree()==12732
    assert R==U*D and U.content()==1
    u.irred(J4,(13,43));u.irred(J16,(13,59));u.irred(J36,(13,17,19,23))

    p,s,X=u.p,u.s,u.X
    G,H=u.G,u.G4
    d=S.cancel((H(p)*G(s)-H(s)*G(p))/(s-p))
    N=d*(X-p)*G(X)+G(s)*(G(p)*H(X)-H(p)*G(X))
    N1=u.bivar(u.fm(N.subs(X,1)))
    Ns=u.bivar(u.fm(S.diff(N,X).subs(X,s)))
    endpoint=u.resultant(B,N1)
    derivative=u.resultant(B,Ns)
    for J,F,R0,prime,s0,gco in [
        (J16,N1,endpoint,17,10,[4,16,15,1]),
        (J36,Ns,derivative,13,2,[12,7,10,1]),
    ]:
        assert (R0%J).is_zero()
        u.root_guard(J,prime,s0)
        a,b,c=[u.at(h,s0,prime)for h in (A,B,F)]
        assert (a.degree(),b.degree(),c.degree())==(108,48,5)
        g=nmod_poly(gco,prime)
        assert a.gcd(b)==b.gcd(c)==g and g.degree()==3 and not g.roots()
        assert g.gcd(b.derivative()).degree()==0
        print('matched exact forbidden guard through simple cubic p block, s label',
              J.degree(),'place',(prime,s0))
    # Full characteristic-zero saturation of this smaller field, because no
    # mere one-to-one simple residue lift is assumed at its multiple factors.
    J=P(J4.coeffs())
    guards=[('N1',coeff(N1,J))]
    a,ea=saturate(coeff(A,J),guards,J)
    b,eb=saturate(coeff(B,J),guards,J)
    assert ea==eb==[('N1',6)] and (len(a)-1,len(b)-1)==(102,42)
    u.root_guard(J4,17,13)
    def red(row):
        # Audit the coefficient denominators *before* specialization.
        assert all(c.denominator%17 for a in row for c in a.coeffs())
        x=[c(QQ(13))for c in row]
        return nmod_poly([int(v.numerator%17)*pow(int(v.denominator%17),-1,17)%17
                           for v in x],17)
    a,b=red(a),red(b)
    assert a.degree()==102 or b.degree()==42
    assert a.gcd(b).degree()==0
    print('degree-four forbidden endpoint saturation powers 6/6, residue gcd one')
    print('exact guarded powers (540,24,6,6); free degree 12732 remains')
    return U
