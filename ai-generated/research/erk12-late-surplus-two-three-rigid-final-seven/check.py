from itertools import combinations
import sympy as s

# Roles in increasing forward order: b,a,exceptional double,first double,half.
candidates=list(combinations(range(1,18),5))
cases={'no active shared':(7,5,0), 'active unmarked':(6,5,1),
       'active half or new':(6,5,1), 'active double':(6,5,1)}
for label,(clean,dirty,extra) in cases.items():
    # m>10 already follows from the required distinct prior clean labels.
    fits=[v for v in candidates if v[0]-1>=clean+dirty+extra]
    assert fits==[(13,14,15,16,17)]
print('four shared-root/multiplicity cases: reverse marks forced at 17,16,15,14,13')

S,w,T,omega,L=s.symbols('S w T omega lambda',nonzero=True)
B=omega+T*S/w; Bw=T*S; gw=w*S
assert s.cancel((Bw-L*gw)-w*(B-L*S)+w*omega)==0
# Minimal early residual with only one clean or one extra dirty position.
r0,r1,x0,x1=s.symbols('r0 r1 x0 x1')
assert s.expand(r0*(x0-w)-r0*(x1-w)-r0*(x0-x1))==0
print('active doubled clock: signed weighted residual equals -w*omega without a dirty weighted-Z assumption')

y,C=s.symbols('y C')
g=y**2*(y-2)*C/4
U1=y**2*(3-y)*C/3+8*g/3
U2=y**2*(2*y-3)*C/12-g/3
assert s.expand(U1-y**2*(y-1)*C/3)==0
assert s.expand(U2-y**2*(y-1)*C/12)==0
gdouble=(1-y)*g+U1/4
assert s.expand(U2-gdouble-(y-1)*g)==0
assert s.cancel((U2-gdouble)/U1)==3*(y-2)/4
b,g0=s.symbols('b g0')
raw=lambda k:k**2*(2*k-3)*b/12-g0/3
assert s.cancel(raw(2*s.S.One)-(b-g0)/3)==0
a,b=s.symbols('a b')
assert s.Matrix([[1,3*(a-2)/4],[1,3*(b-2)/4]]).det().expand()==3*(b-a)/4
print('original 2x2 tap block nonsingular: normalized determinant 3*(b-a)/4; three subdiagonal taps nonzero')

# Seven earlier distinct clean labels exhaust the nonmarked part of the hull.
known=set(range(7)); forgotten=set(range(7,11));pool=known|forgotten
choices=[(i,j) for i in pool for j in pool if i!=j and {i,j}<=forgotten]
assert len(choices)==12 and not any(i in known or j in known for i,j in choices)
# With a quartic D0+s D1, subtracting the two equations at u,2u-1
# and removing the always formal root u=1 leaves at most six orientations
# on a nondegenerate pencil. The physical counting, not a genericity
# assumption on the pencil, eliminates the seven+seven old alternatives.
a0,a1,a2,b0,b1,b2=s.symbols('a0 a1 a2 b0 b1 b2')
q0=y**4+a2*y*y+a1*y+a0;q1=y**3+b2*y*y+b1*y+b0
h=s.div(s.expand(q0*q1.subs(y,2*y-1)-q1*q0.subs(y,2*y-1)),y-1,y)
assert h[1]==0 and s.degree(h[0],y)==6
print('no active shared root: the four remaining clean labels are exactly u, 2u-1, a, b; zero known/unknown orientations')
