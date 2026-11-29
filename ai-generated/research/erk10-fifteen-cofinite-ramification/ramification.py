#!/usr/bin/env python3
"""Divisor parity refinements on the geometric degree-12 line curve."""
import sys
from pathlib import Path
sys.argv.append('--exact-norm')
here=Path(__file__).resolve().parent
ns={'__name__':'_curve_degree'}
exec(compile((here.parent/'erk10-fifteen-cofinite-bounds'/'degree.py').read_text(),'degree.py','exec'),ns)
globals().update({k:v for k,v in ns.items() if not k.startswith('__')})
# Polynomial pseudoremainder by the cubic: F_3^8 H = (multiple of F) + h0.
h0=rad
for j in range(10,2,-1):
 lead=sum((v*t**i for (i,k),v in h0.items() if k==j),zero)
 h0=h0*F3-lead*r**(j-3)*U
hh=[toS(sum((v*t**i for (i,k),v in h0.items() if k==j),zero))for j in range(3)]
common=hh[0].gcd(hh[1]).gcd(hh[2])
lc=toS(F3).monic()
# Explicit simple valuation w.r.t. squarefree q (all exceptional q are irreducible).
def valuation(a,q):
 n=0
 while a.rem(q).is_zero:a=a.exquo(q);n+=1
 return n
exc=[(z.monic(),k) for q,k in qsq if k>1 for z,_ in q.factor_list()[1]]
for q,k in exc:
 print('exceptional factor degree/norm multiplicity/pr(h) common valuation',q.degree(),k,valuation(common,q),flush=True)
# At an lc-root, reduce H modulo the finite-root quadratic F2*r^2+F1*r+F0.
# Avoid an expensive coefficient-field solve by projective pseudodivision then gcd.
coeff=lambda y,j:toS(sum((v*t**i for (i,k),v in y.items() if k==j),zero))
fr=[coeff(U,i).rem(lc)for i in range(3)]; hr=[coeff(rad,i).rem(lc)for i in range(11)]
assert fr[2].gcd(lc).degree()==0
for j in range(10,1,-1):
 lead=hr[j]
 hr=[(x*fr[2]).rem(lc)for x in hr]
 for l in range(3):hr[j-2+l]=(hr[j-2+l]-lead*fr[l]).rem(lc)
rr=(fr[2]*hr[0]**2-fr[1]*hr[0]*hr[1]+fr[0]*hr[1]**2).rem(lc)
print('finite roots above cubic lc, gcd of resultant with lc',rr.gcd(lc).degree(),'remainder degrees',[h.degree()for h in hr[:2]],flush=True)
print('top t homogeneous F/H resultant',int(S.Poly.from_list([u[-1]for u in AU][::-1],y).resultant(S.Poly.from_list([u[-1]for u in AH][::-1],y)))!=0,flush=True)
# A verifiable finite-exception test for good geometry, independently of all physical tableau guards.
# Keep the scalar used when making F integral, and the one used when making H primitive.
def primitive_scale(z):
 den=math.lcm(*(int(v.denominator)for v in z.values()))
 num=math.gcd(*(int(v*den)for v in z.values()))
 return Fraction(num,den)
sf=lambda q:q.clear_denoms(convert=True)[1].primitive()[1]
Q=sf((sq*toS(disc)).sqf_part());LC=sf(lc)
R0int=calc(0)
assert R0int and Q.degree()==213
# The finite-root gcd test was done over Q[t]/lc.  Clearing denominators on its
# actual residue polynomial leaves an integral witness; invert denominators in
# the modular divisions, fixed polynomial coefficients and leading coefficients.
def pd(q):return int(q.clear_denoms()[0])
dextra=math.prod(pd(q)for q in fr+hr+[rr,lc])
# Intermediate monic reduction modulo lc introduced only denominators dividing the
# leading coefficient of the primitive LC and those initially present in F,H.
scalar=Fraction(gcd,denom);sH=primitive_scale(rad)
ct=abs(int(R0int)*scalar.numerator*scalar.denominator*sH.numerator*sH.denominator*int(Q.LC())*int(LC.LC())*dextra)
ct*=abs(int(toS(disc).clear_denoms(convert=True)[1].content())*int(toS(F3).clear_denoms(convert=True)[1].content()))
rr0=sf(rr)
# The finite-root norm rr was primitively normalized; retain its content.
rrs=rr.clear_denoms(convert=True)[1].content();ct*=abs(int(rrs))
def good_geometry(p):
 if p<=13 or ct%p==0:return False
 Qp=S.Poly.from_list([int(x)%p for x in Q.all_coeffs()],Tvar,modulus=p)
 if Qp.gcd(Qp.diff()).degree():return False
 Lp=S.Poly.from_list([int(x)%p for x in LC.all_coeffs()],Tvar,modulus=p)
 rp=S.Poly.from_list([int(x)%p for x in rr0.all_coeffs()],Tvar,modulus=p)
 # F2(t) does not vanish at an lc root: otherwise two cusp roots might merge at infinity.
 # Already forced by the outer discriminant; the finite quadratic has nonzero leading term.
 return not Lp.gcd(rp).degree()
pp=list(S.primerange(17,200))
print('test for good geometry only on primes 17..199; accept',[p for p in pp if good_geometry(p)],flush=True)
print('test rejects (may still be good)',[p for p in pp if not good_geometry(p)],flush=True)
print('explicit bad-prime sieve: deg Q(t), deg LC(t), deg rr(t), bits of |ct|:',Q.degree(),LC.degree(),rr0.degree(),ct.bit_length(),flush=True)
