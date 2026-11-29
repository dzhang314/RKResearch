"""Exact symbolic replay of the early double-dirty compatibility."""
import sympy as S
u,v,w,A,B=S.symbols('u v w A B')
s1=w+A; s2=w*A+B; s3=w*B
sol=S.solve([S.Rational(1,5)-s1/4+s2/3-s3/2,
             S.Rational(1,6)-s1/5+s2/4-s3/3],(A,B))
pair_sum,pair_prod=(S.factor(sol[x]) for x in (A,B))
d=10*w*w-12*w+3
assert S.cancel(d*pair_sum)==12*w*w-15*w+4
assert S.cancel(5*d*pair_prod)==15*w*w-20*w+6
# The first two anchor moment equations cannot both hold if d=0.
assert S.gcd(d,12*w*w-15*w+4)==1
ss=u+v+w
pp=u*v+u*w+v*w
def K(x):
    return S.Rational(1,4)+(x-ss)/3+(x*x-ss*x+pp)/2
z=S.cancel((K(u)*u*u*(2*v-u)-K(v)*v*v*(2*u-v))/(u-v))
q,remainder,generators=S.symmetrize(S.expand(z),[u,v],formal=True)
assert remainder==0
z=S.factor(q.subs({generators[0][0]:pair_sum,generators[1][0]:pair_prod}))
assert S.cancel(z-(w-1)**2/(10*d))==0
assert pair_sum.subs(w,1)==1 and pair_prod.subs(w,1)==S.Rational(1,5)
print("the calibrated regular early surplus is (w-1)^2/(10(10w^2-12w+3))")
print("the only real tied anchor has first two nodes solving X^2-X+1/5")
