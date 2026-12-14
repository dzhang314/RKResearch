
# Run after the tracked clock-one helper and the (4,6) geometry prefix.
# The primitive normalized bridge and one local guard for one-omission transversality.
from sympy.polys.rings import ring
EE=mul(mul([1,-X],[1,-Z]),[1,-A0,B0])
QQ=s.expand(sum((720//factorial(i))*EE[6-i]*s.prod(u+j for j in range(2,i)) for i in range(2,7)))
assert QQ.coeff(u,4)==1
Jx=sum(v*s.Rational(1,i+1) for i,v in enumerate(mul([0,1],mul([-Z,1],[B0,-A0,1]))))
R,x,z=ring('x,z',s.QQ)
def put(f):return R.from_expr(f.subs({X:x.as_expr(),Z:z.as_expr()}))
D=put(Delta).exquo(x-1);U=put(NS).exquo(x-1);V=put(NV).exquo(x-1)
def numerator(v):
    f=s.Poly(v,A0,B0)
    assert f.total_degree()<=1
    return put(f.nth(0,0))*D+put(f.nth(1,0))*U+put(f.nth(0,1))*V
q1,q2,q3=[numerator(QQ.coeff(u,i)) for i in (1,2,3)]
D1=(1-z)*(720*(1-x)*numerator(Jx)-q1)
G=D1**3-(x-z)*q2*D1**2+(x-z)**2*q1*q3*D1-(x-z)**3*q1**2*D
B=G.exquo(G.gcd(D**3)).exquo(x-1).exquo((x-z)**3)
BB=s.Poly(B.as_expr().subs({x.as_expr():X,z.as_expr():Z}),X,Z,domain=s.QQ).primitive()[1]
assert (BB.degree(X),BB.degree(Z))==(9,14)
assert all(w.q==1 for w in BB.coeffs()) and BB.is_irreducible
print("irreducible normalized bridge, bidegree (9,14)",flush=True)

K=s.GF(31);r,t=K(16),K(30)
def ev(f):
    return sum(K.convert(v)*r**i*t**j for (i,j),v in s.Poly(f,X,Z,domain=s.QQ).terms())
assert not ev(BB.as_expr()) and r!=t and r!=K(1) and t!=K(1)
d0=ev(Delta);assert d0
S,V=ev(NS)/d0,ev(NV)/d0
assert (S,V)==(K(9),K(17))
E,pr=quadratic(K,S,V)
a,b,z,x=E(0,1),E(S,-1),E(t),E(r)
c=[E(0),a,b,z,x]
assert pr(c[i]-c[j] for i in range(5) for j in range(i)).norm()
m,p,h,W=pair_data(c,pr)
pix=pr(x-y for y in c[:4])
q1x=ev(QQ.coeff(u,1).subs({A0:int(S),B0:int(V)}))
Wxx=E(q1x)/(720*pix)
T=m[4]*(1-x)-Wxx;g5=Wxx/((1-z)*T)
d=a*W(1,2)/(p*m[2])
assert (p.norm(),m[2].norm(),d.norm(),T.norm(),g5.norm())==tuple(map(K,(2,23,19,4,10)))
C=(x-b)/(1-z)+(z-b)*g5-6*(a+2*x+z)+14
e=b*(a-b)/d+720*(1-z)*(x-b)*d*W(2,3)/p+C
cleared=b*(a-b)*m[2]**2*p**3 +720*(1-z)*(x-b)*(a*W(1,2))**2*W(2,3)
cleared+=C*p**2*a*W(1,2)*m[2]
assert not (cleared-p**3*d*m[2]**2*e)
assert e.norm()==K(2) and cleared.norm()==K(19)
print("local bridge root (31,16,30): one-omission norm 2, cleared norm 19",flush=True)
