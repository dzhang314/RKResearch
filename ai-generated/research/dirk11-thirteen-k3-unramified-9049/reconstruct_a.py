from flint import fmpz_mod_poly_ctx,fmpz_poly
import argparse
import json
from pathlib import Path
from time import monotonic

d=Path(__file__).resolve().parent
parser=argparse.ArgumentParser(description="Trace reconstruction of the exact a and optionally p0 clocks")
parser.add_argument("exponent",type=int)
parser.add_argument("--p0",action="store_true")
parser.add_argument("--output",type=Path)
args=parser.parse_args()
seed=json.loads((d.parent/'dirk11-thirteen-k3-clock-field'/'seed-9049.json').read_text())
coeff=list(map(int,json.loads((d/'d360.json').read_text())))
p=9049
e=args.exponent; assert e>=2; start=monotonic()
j4=[1,-14,56,-84,42];j5=[-1,20,-120,300,-330,132]
def lift(e):
    roots=[seed['roots']['a'],seed['roots']['p0']]
    inverses=[None,None]
    k=1
    while k<e:
        old=k;k=min(2*k,e); m=p**k
        R=fmpz_mod_poly_ctx(m); z=R.gen()
        F=R(coeff)*pow(coeff[-1],-1,m)
        def mul(x,y):return x.mul_mod(y,F)
        def ev(c,x):
            o=R.zero()
            for q in reversed(c):o=mul(o,x)+q
            return o
        u,v=ev(j4,z),ev(j5,z)
        h=[mul((j5[i]*u-(j4[i] if i<5 else 0)*v),z.pow_mod(i,F)) for i in range(6)]
        for i in range(5,0,-1):h[i-1]+=h[i]
        assert not h[0]
        Q=h[1:]
        def update(i,Q):
            DQ=[j*Q[j] for j in range(1,len(Q))]
            a=R(roots[i])
            value=ev(DQ,a)
            if inverses[i] is None:
                P=fmpz_mod_poly_ctx(p)
                w=P([int(x)%p for x in value.coeffs()]).inverse_mod(P(seed['modulus']))
                inverses[i]=[int(x) for x in w.coeffs()]
            w=R(inverses[i])
            w=mul(w,2-mul(value,w))
            a=a-mul(ev(Q,a),w)
            assert not ev(Q,a)
            roots[i]=[int(x) for x in a.coeffs()]
            value=ev(DQ,a)
            w=mul(w,2-mul(value,w))
            assert mul(w,value)==1
            inverses[i]=[int(x) for x in w.coeffs()]
            return a
        a=update(0,Q)
        if args.p0:
            S=Q.copy()
            for j in range(4,0,-1):S[j-1]+=mul(a,S[j])
            assert not S[0]
            s0,s1,s2,l=S[1:]
            update(1,[-18*s0,6*s1-9*s0,s1-3*s2-s0,2*l])
        print(f"Lifted {'a and p0' if args.p0 else 'a'} to {k}; elapsed {monotonic()-start:.2f}s",flush=True)
    return roots

# For beta=t^9*Q_lead*a integral, the power-basis numerator
# P=beta*D'(z) consists of traces of beta times the integral binary
# form basis. Recover its integer coefficients by centered lifting.
m=p**e
a,p0=lift(e)
t=49898940326153745887083539334598098849623833636168814344480370
d360=fmpz_poly(coeff)
R=fmpz_mod_poly_ctx(m); Z=R.gen(); D=R(coeff)*pow(coeff[-1],-1,m)
lead=Z**5*132*R(j4)
assert lead.degree()<=9
dot=R(d360.derivative().coeffs())
def trace_lift(value,weight,upper):
    assert 2*upper<m,(upper.numerator.bit_length()-upper.denominator.bit_length(),m.bit_length())
    expr=value.mul_mod(weight,D).mul_mod(dot,D)
    vals=[int(expr[i]) for i in range(360)]
    vals=[v if 2*v<m else v-m for v in vals]
    assert max(map(abs,vals))<=upper
    return vals
from fractions import Fraction as Q
trace_bound=sum(abs(v) for v in coeff)*Q(9,5)**359*360
A_bound=2*t**9*53088*Q(9,5)**9
vals=trace_lift(R(a),lead*(t**9),A_bound*trace_bound)
# Independently check the fourth-degree equation with a=P/V in Q[z]/D.
# The exact divisibility of the cleared polynomial never uses dense
# inversions or rational reconstruction of individual coefficients.
x=fmpz_poly([0,1]); u=fmpz_poly(j4);v=fmpz_poly(j5)
raw=[x**i*(j5[i]*u-(j4[i] if i<5 else 0)*v) for i in range(6)]
for k in range(5,0,-1):raw[k-1]+=raw[k]
assert raw[0]==0
P=fmpz_poly(vals)
V=raw[5]*t**9*d360.derivative()
assert raw[5]==x**5*132*u
P9049=fmpz_mod_poly_ctx(p)
F9049=P9049(seed["modulus"])
def verify(P,V,cs):
    # Clearing denominators first keeps this in Z[z]. The exact quotient
    # by the primitive D360 is integral by Gauss's lemma.
    assert P9049(V.coeffs())%F9049 != 0
    defect=fmpz_poly([0])
    for i,q in enumerate(reversed(cs)):
        defect=defect*P+q*V**i
    assert divmod(defect,D360)[1]==0
D360=d360
verify(P,V,raw[1:])
assert (P9049(P.coeffs())-P9049(V.coeffs()).mul_mod(P9049(seed["roots"]["a"]),F9049))%F9049==0
out={"a_numerator":[str(x) for x in vals]}
print(f"Exact quartic root a: maximum numerator coefficient bits {max(abs(x).bit_length() for x in vals)}",flush=True)
if args.p0:
    # Clear p0's polynomial using t^9*C_a^3; C_a=t^9*Q_lead.
    c_a=lead*(t**9)
    weight=c_a.pow_mod(3,D).mul_mod(lead*(2*t**9),D)
    P_bound=2*t**9*2247048*Q(9,5)**9*A_bound**3
    goods=trace_lift(R(p0),weight,P_bound*trace_bound)
    pr=fmpz_poly(goods)
    pv=(raw[5]*(t**9))**3*(raw[5]*(2*t**9))*d360.derivative()
    cs=raw[1:]
    hs=[]
    for i in range(4):
        hs.append(sum(cs[j]*P**(j-i-1)*V**(4-j+i) for j in range(i+1,5)))
    assert hs[3]==cs[4]*V**3
    verify(pr,pv,[-18*hs[0],6*hs[1]-9*hs[0],hs[1]-3*hs[2]-hs[0],2*hs[3]])
    assert (P9049(pr.coeffs())-P9049(pv.coeffs()).mul_mod(P9049(seed["roots"]["p0"]),F9049))%F9049==0
    print(f"Exact conditional cubic root p0: maximum numerator coefficient bits {max(abs(x).bit_length() for x in goods)}",flush=True)
    out["p0_numerator"]=[str(x) for x in goods]
if args.output:
    args.output.write_text(json.dumps(out,separators=(",",":"))+"\n")
