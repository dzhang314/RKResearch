"""Literal generic RK4 old bank, true word quotient and fifth determinant frame."""
import sympy as S
Q=S.Rational
a,b,x,T=S.symbols('a b x T',real=True)
c=S.Matrix(list(map(S.sympify,(0,a,b,1,1))))
cp=lambda k:c.applyfunc(lambda v:v**k)
fac=lambda v:v.applyfunc(S.factor)
C=S.diag(*c)
def card(y):
    p=S.prod(T-v for v in c[:4] if v!=y)
    return S.factor(S.integrate(p,(T,0,1))/p.subs(T,y))
w=S.Matrix([[card(y)for y in c[:4]]+[0]])
s=b*(b-a)/(2*a*(1-2*a))
u=S.factor(1/(24*w[3]*s*a))
t=S.factor((1/(6*w[3])-w[2]*s*a/w[3]-u*b)/a)
L=S.Matrix([[0,0,0,0,0],[a,0,0,0,0],[b-s,s,0,0,0],
            [1-t-u,t,u,0,0],list(w)])
assert fac(L*S.ones(5,1)-c)==S.zeros(5,1)
for h,q in [(cp(0),1),(c,Q(1,2)),(cp(2),Q(1,3)),(L*c,Q(1,6)),
    (cp(3),Q(1,4)),(C*L*c,Q(1,8)),(L*cp(2),Q(1,12)),(L*L*c,Q(1,24))]:
    assert S.factor((w*h)[0]-q)==0
d=fac(L*c-cp(2)/2)
D4=6*a*b-4*a-4*b+3
assert d==fac(S.Matrix([0,-a*a/2,-a*b*(2*b-1)/(2*(2*a-1)),
                         -a*(2*b-1)/(2*D4),0]))
def fit(v,n):
    q=S.factor(S.interpolate([(c[j],S.factor(v[j]/d[j]))for j in range(1,n+1)],x))
    assert fac(v-S.diag(*[q.subs(x,t)for t in c])*d)==S.zeros(5,1)
    return q
E=fit(fac(L*cp(2)-cp(3)/3),2)
F=fit(fac(L*d),2)
G=fit(fac(L*C*d),3)
V=fit(fac(L*cp(3)-cp(4)/4),3)
M=S.Matrix.hstack(cp(0),cp(2)-E*c,d-F*c,C*d-G*c,cp(3)-V*c).T
rhs=S.Matrix([x,x**3/3-E*x*x/2,-F*x*x/2,-G*x*x/2,x**4/4-V*x*x/2])
D=2*a*b*x-a*b-a*x-b*x+x
out=-a*a*b*(a-1)*(a-b)*(b-1)*(x-1)*D/(4*(2*a-1)*D4)
assert S.factor(M.det(method='domain-ge')-out)==0
assert fac(M.subs(x,1)*w.T-rhs.subs(x,1))==S.zeros(5,1)
fifth=fac(L*C*C*d)
A=S.factor(S.Matrix.hstack(d,C*d,C*C*d,fifth)[1:,:].det(method='domain-ge'))
assert A!=0
print('true generic RK4 bank: three live quadratic defects at a,b,1')
print('past-four physical word-displacement determinant:',A)
print('actual quintuple row determinant:',S.factor(out))
print('x=1 literal output is a solution; remaining singularities are Delta_x=0')
print('PASS: original physical words and guarded row-six frame')
