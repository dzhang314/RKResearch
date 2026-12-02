"""Standard symbolic derivation using independent H and H2 calibration."""
import sympy as S
a=S.Integer(1); b,c,z=S.symbols("b c z")
Q=S.Rational
F=S.factor
def bar(xs,vs,t):
    return F(sum(v*S.prod(t-r for r in xs if r!=u)/S.prod(u-r for r in xs if r!=u)
                 for u,v in zip(xs,vs)))
Da=a**3/6
Db=F(b**3*(b-2*a)*(z-a)/(6*(b-z)*(2*b-a)))
X=F((b**3/6-Db)/(a*(b-a)))
da=a/2;db=F(b/2-(a/b)*X)
L4=lambda t:F(3*da+(t-a)*(b-da)/(z-a))
H_b=F(db+X*Da/Db)
H=lambda t:F(da+(t-a)*(H_b-da)/(b-a))
dz=F(H(z)-Da/(a*(a-b))-Db/(b*(b-a)))
L5=bar((a,b,z),(9*a*a/5,F((X*a**4+db*b**4-b**5/5)/Db),a*a+a*b+b*b),c)
H2=bar((a,b,z),(da*a,F(db*b+X*Da*a/Db),F(dz*z+(Da-Db)/(a-b))),c)
s1=a+b+c;s2=a*b+a*c+b*c;s3=a*b*c
A=F(L5-s1*L4(c)+s2);B=F(-(c**5/5-s1*c**4/4+s2*c**3/3-s3*c**2/2))
m=(A*c*c/2,A*c**3/3+B,A*c**4/4+B*L4(c))
taps=[]
for t in (a,b,c):
    u,v=[x for x in (a,b,c) if x!=t]
    taps.append(F((m[2]-(u+v)*m[1]+u*v*m[0])/(t*(t-u)*(t-v))))
expr=F(taps[0]*A*Da*(a-z)+taps[1]*A*Db*(b-z)+taps[2]*B*(c-z)+A*B*(z*H(c)-H2))
W=b*b*c+b*b-4*b*c+b+c
want=-c**3*(b-c)*(z-c)**2*(c-1)*W**2/(200*(b-2)**2*(2*b-1)*(z-1))
assert S.cancel(expr-want)==0
assert S.cancel(A-(z-c)*((4*b*b-13*b+4)*c+b*b+b)/(10*(b-2)*(z-1)))==0
assert S.cancel(B+c**3*(5*b*c-10*b-3*c*c+5*c)/60)==0
print("formal undivided three-variable residual and fixed primitive factorizations verified")
