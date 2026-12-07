"""Exact cancellation of the freely varying inlet and two independent good places."""
from itertools import permutations
import sympy as s
from flint import nmod_poly as N

X,m,t=s.symbols("X m t")
e=m*(1+1/t)+s.Rational(1,2)
pc=1-3*X/t+(4/t-2)*X**2
kap=1-(4/t-2)*m
assert s.rem(X**2-e*X+m-kap*((1+t)*X-t)/(4-2*t),pc,X)==0
quint=48*X**5-324*X**4+890*X**3-1245*X**2+880*X-250
assert s.Poly(quint,X,modulus=7).is_irreducible

def replay(p):
    assert s.isprime(p)
    X=N([0,1],p);one=N([1],p)
    def iv(a):return pow(int(a)%p,-1,p)
    def I(f):return N([0]+[int(a)*iv(i+1) for i,a in enumerate(f.coeffs())],p)
    fixed=132*X**5-330*X**4+300*X**3-120*X**2+20*X-1
    nodes=[1]+sorted(int(x) for x,mu in fixed.roots() if mu==1)
    assert len(set(nodes))==6 and 0 not in nodes
    quint=48*X**5-324*X**4+890*X**3-1245*X**2+880*X-250
    roots=[int(x) for x,mu in quint.roots() if mu==1]
    assert len(roots)==1
    v=roots[0]
    t=v*(4*v*v-9*v+5)*iv(6*v*v-15*v+10)%p
    P=1-3*iv(t)*X+(4*iv(t)-2)*X**2
    assert P.degree()==2 and len({0,1,t,v})==4
    k=X*(X-1)*(X-iv(2));S=(X-t)*k
    H=I(S); W=X*(X-1)*(X-t)*P
    M=iv(4-2*t)*((1+t)*X-t)*(X-1)*(X-t)*(X-v)
    g,C,_=M.xgcd(P)
    assert g==one and (C*M)%P==one
    assert I(W)(v)==I(H)(v)==0 and H(v)!=0 and W(v)!=0
    for first,second in permutations(nodes,2):
        scale=first*iv(v)%p; Z=second*iv(scale)%p
        den=((Z-v)*int(H(Z))-int(I(H)(Z)))%p
        gamma=(int(I(H)(Z))-int(I(W)(Z))*int(H(v))*iv(W(v)))*iv(den)%p
        G=H-gamma*(X-v)*S
        assert gamma and int(I(G)(Z))*int(W(v))%p==int(I(W)(Z))*int(H(v))%p
        rows=[]
        for T in (W,G):
            f=I(T);d1=int(f(1))*iv(H(1))%p;dt=int(f(t))*iv(H(t))%p
            d=d1+(dt-d1)*iv(t-1)*(X-1)
            residual=((f-d*H)*C)%P
            lin=residual+gamma*(d-int(T(v))*iv(H(v))*(X-v))
            assert lin.degree()<=1
            rows.append((int(lin[0]),int(lin[1])))
        a,b=rows
        assert (a[0]*b[1]-a[1]*b[0])%p!=0
    print(f"{p}: simple fifth-dirty residue {v}, both primitive denominators are units, and 30/30 unordered-inlet-independent two-by-two determinants are nonzero (ordered fixed pairs).")

print("Irreducible quintic over Q (degree preserved and irreducible mod 7); the initial dirty quadratic modulo P loses its free parameter up to the nonzero scalar kappa.")
replay(1321)
replay(10000019)
print("In the complete six-dirty branch at least one of the first two nonzero clean abscissae must be fixed; no unrestricted stage-count change.")
