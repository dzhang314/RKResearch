"""Final multidirty exclusion over the actual quintic field and two distinct good places."""
from itertools import permutations
import sympy as s
from sympy.polys.rings import ring
from flint import nmod_poly as N
x=s.symbols("x")
q=48*x**5-324*x**4+890*x**3-1245*x**2+880*x-250
assert s.Poly(q,x,modulus=7).is_irreducible
K=s.QQ.alg_field_from_poly(s.Poly(q,x),alias="v")
v=K.unit;Q=K.convert
F,X=ring("X",K)
t=v*(4*v**2-9*v+Q(5))/(6*v**2-15*v+Q(10))
I=lambda f:F.from_dict({(i+1,):c/(i+1) for (i,),c in f.items()})
P=1-3*X/t+(Q(4)/t-2)*X**2;B=(X-t)*X*(X-1)*(X-Q(s.Rational(1,2)))
H=I(B);W=X*(X-1)*(X-t)*P;T=(X-v)*B
eta=v*(v-1)*(t-1)/(2*(2*t-1)*P(v))
G=H-eta*W
def A(f):
    d1,d2=I(f)(1)/H(1),I(f)(t)/H(t)
    return d1+(d2-d1)/(t-1)*(X-1)
dt,dg=A(T),A(G)
assert dt[(0,)]*dg[(1,)]!=dt[(1,)]*dg[(0,)]
lhs=I(T)*dg-I(G)*dt;div=X**2*(X-1)*(X-t)*(X-v)**2
lin,rem=lhs.div(div)
assert not rem and lin.degree()==1 and lhs.degree()==7
y=-lin[(0,)]/lin[(1,)]
assert y==(437073185-1039741875*v+999788030*v**2-451068012*v**3+80434704*v**4)/28897345
assert len({K.zero,K.one,t,v,y})==5 and dt(y)
hy=I(T)(y)/dt(y)
assert I(G)(y)==dg(y)*hy
print("Over the irreducible quintic field: nonzero affine determinant, degree-seven compatibility polynomial with exact root pattern 0²,1,t,v²,y, and nonzero D_T(y).")
for p,v,want in [(1321,122,(104,148,1305,518,884)),(10000019,3803654,(2488641,9849206,4927832,95939,495686))]:
    assert s.isprime(p)
    X=N([0,1],p);iv=lambda a:pow(int(a)%p,-1,p)
    Q=48*X**5-324*X**4+890*X**3-1245*X**2+880*X-250
    assert Q(v)==0 and Q.derivative()(v)!=0
    t=v*(4*v*v-9*v+5)*iv(6*v*v-15*v+10)%p
    P=1-3*iv(t)*X+(4*iv(t)-2)*X**2
    B=(X-t)*X*(X-1)*(X-iv(2))
    def I(f):return N([0]+[int(a)*iv(i+1) for i,a in enumerate(f.coeffs())],p)
    H=I(B);W=X*(X-1)*(X-t)*P; T=(X-v)*B
    eta=v*(v-1)*(t-1)*iv(2*(2*t-1)*int(P(v)))%p
    G=H-eta*W
    def A(f):
        d1=int(I(f)(1))*iv(H(1))%p;d2=int(I(f)(t))*iv(H(t))%p
        return d1+(d2-d1)*iv(t-1)*(X-1)
    dt,dg=A(T),A(G);det=I(T)*dg-I(G)*dt
    div=X**2*(X-1)*(X-t)*(X-v)**2
    lin,rem=divmod(det,div)
    assert not rem and lin.degree()==1
    y=-int(lin[0])*iv(lin[1])%p
    assert y==(437073185-1039741875*v+999788030*v**2-451068012*v**3+80434704*v**4)*iv(28897345)%p
    h=int(I(T)(y))*iv(dt(y))%p
    gy=(int(G(y))-h)%p;ty=int(T(y))
    assert (t,y,h,gy,ty)==want and int(I(G)(y))==int(dg(y))*h%p
    L=gy*T-ty*G
    fixed=132*X**5-330*X**4+300*X**3-120*X**2+20*X-1
    nodes=[1]+[int(a) for a,m in fixed.roots() if m==1]
    assert len(set(nodes))==6 and 0 not in nodes
    for a,b in permutations(nodes,2):
        Z=v*b*iv(a)%p
        assert Z!=y and I(L)(Z)!=0
    print(f"{p}: v={v}, t={t}, fourth clean y={y}, actual G(y)={gy}; y is nonfixed and 30/30 candidate next fixed primitives are nonzero.")
print("All multidirty cases are excluded in the stated one-adjoint, single-clock-second-adjoint real 19-stage chart. No unrestricted stage-count change.")
