
# Run after the sealed singleton-1 helper and V5 symbolic prefixes.
# globals MOD23_SOURCE and INFINITY_SOURCE are the sealed checker texts.
from collections import Counter
from math import prod
from sympy.polys.agca.extensions import FiniteExtension
from sympy.polys.rings import ring

D=s.lcm(s.fraction(s.cancel(ss-sz))[1],s.fraction(s.cancel(vv/sz))[1])
U=s.cancel(D*(ss-sz)); V=s.cancel(D*vv/sz)
geo=s.fraction(s.cancel(sz**2-geometry(sx)[0]*sz+geometry(sx)[2]))[0]
rhs=s.fraction(s.cancel(sz**3+geometry(sx)[1]*sz-geometry(sx)[3]))[0]
assert s.expand(D-30*geo)==0

def trim(v):
    while v and not v[-1]:v.pop()
    return v
def rem(a,b):
    a=a.copy()
    while a and len(a)>=len(b):
        j=len(a)-len(b);q=a[-1]/b[-1]
        for i,v in enumerate(b):a[i+j]-=q*v
        trim(a)
    return a
def mon(v):return [u/v[-1] for u in v] if v else []
def gcd(a,b):
    while b:a,b=b,rem(a,b)
    return mon(a)
def peval(p,x):
    r=0
    for v in reversed(p):r=r*x+v
    return r
def put(p,K,x):
    A=s.Poly(p,sz)
    return trim([sum(K.convert(c)*x**j for (j,),c in s.Poly(A.nth(i),sx).terms())
                 for i in range(A.degree()+1)])

# Degree at most two representatives suffice for the remaining cubic in S.
def quotient(K,g):
    class F:
        def __init__(self,a=0):
            self.a=trim(list(a) if isinstance(a,(tuple,list)) else
                        list(a.a) if type(a) is F else [K(a)])
        def __add__(a,b):
            b=F(b);v=a.a+[K(0)]*max(0,len(b.a)-len(a.a))
            for i,w in enumerate(b.a):v[i]+=w
            return F(v)
        __radd__=__add__
        def __neg__(a):return F([-u for u in a.a])
        def __sub__(a,b):return a+-F(b)
        def __rsub__(a,b):return F(b)+-a
        def __mul__(a,b):
            b=F(b)
            return F(rem(trim(mul(a.a,b.a)),g)) if a.a and b.a else F()
        __rmul__=__mul__
        def __pow__(a,n):
            r=F(1)
            for _ in range(n):r=r*a
            return r
    return F,F((K(0),K(1)))

def tail_cubic(K,x,z):
    G,S=ring('S',K)
    _,_,g,d=geometry(x)
    X,Z=G(x),G(z)
    e=mul(mul([1,-X],[1,-X]),[Z,Z*(Z-S),G(g)*S+G(d)])
    out=[G(0)]*5
    for j in range(2,7):
        v=[(720//factorial(j))*e[6-j]]
        for k in range(2,j):v=mul(v,[k,Z-X])
        for i,p in enumerate(v):out[i]+=p
    f=factor_res(out,Z)
    return [f.get((i,),K(0)) for i in range(f.degree()+1)]

circuit=MOD23_SOURCE.split('\nPi=[1]\n',1)[1].split('\nearly_p=p',1)[0]
circuit='Pi=[1]\n'+ '\n'.join(line for line in circuit.splitlines() if not line.startswith('print('))
def circuit_pair(clocks,E):
    env=dict(cs=clocks,lam=E(1),mul=mul,factorial=factorial)
    exec(circuit,env)
    return env['CU'],env['GL']

spill=s.Poly(s.resultant(R,D,sz),sx,modulus=23)
facs={f.monic().as_expr():i for f,i in spill.factor_list()[1]}
assert facs=={sx+3:1,sx+5:1,sx-11:1,sx-10:1,sx-1:2,sx-9:3,sx-6:3,sx-3:3,
              sx**2+2*sx+5:1,sx**2+5*sx-10:1,sx**2-6*sx+4:1,sx**3-5*sx**2-6*sx+11:3}
finite=Counter(); pole=Counter(); zero_z=[]
for f,_ in spill.factor_list()[1]:
    assert f.is_irreducible
    K=FiniteExtension(f.monic());x=K.generator
    G=gcd(put(D,K,x),put(R,K,x))
    if len(G)==3:
        assert f.monic().as_expr()==sx-1
        K=s.GF(23);x=K(1)
        G=gcd(put(D,K,x),put(R,K,x))
        Z=s.Poly.from_list(G[::-1],sz,domain=K)
        assert Z.monic()==s.Poly(sz*sz-sz-9,sz,modulus=23) and Z.is_irreducible
        K=FiniteExtension(Z);x=K(1);z=K.generator
    else:
        assert len(G)==2
        z=-G[0]
    if not z:
        zero_z.append(f.monic().as_expr())
        continue
    assert (4*x-3)*(3*x-2)
    if not peval(put(rhs,K,x),z):
        g=tail_cubic(K,x,z);assert len(g)==4 and g[-1]
        F,S=quotient(K,mon(g))
        _,_,gamma,delta=geometry(x)
        E,pr=quadratic(F,S-F(z),(F(gamma)*S+F(delta))*F(K(1)/z))
        c=[E(0),E(0,1),E(S-F(z),-1),E(F(z)),E(F(x))]
        C,G=circuit_pair(c,E)
        assert gcd(g,gcd(C.norm().a,G.norm().a))==[K(1)]
        finite[f.degree()]+=1
        print("finite S, no common residue for center/lead",f.as_expr(),z,flush=True)
    else:
        _,_,gamma,_=geometry(x); f0=gamma/z
        c=[K(0),f0,z,x]
        P=[prod(v-w for j,w in enumerate(c) if j!=i) for i,v in enumerate(c)]
        J0=[J(c,i) for i in range(4)]
        assert all(P) and J0[1] and x+z-f0
        M=(P[0]*J0[1]*f0+(J0[0]-J0[1])**2/2)/f0**2
        W=((f0-z)**2*M-(J0[1]-J0[2])**2/2)/(P[1]*P[2])
        C=-x*f0*(f0-x)*(z-x)*W-(K(1)/2-x)**3/6
        assert M and C
        pole[f.degree()]+=1
        print("noncolliding pole, finite center is a unit",f.as_expr(),z,C,flush=True)
assert finite==Counter({1:3,3:1}) and pole==Counter({1:3,2:3})
assert set(zero_z)=={sx+5,sx-10}

# Reuse the preceding x/z-infinity checker’s precision-tracking Laurent ring
# with scalar coefficients in QQ or a quadratic number field.
laurent='class L:'+INFINITY_SOURCE.split('class L:',1)[1].split('\nt=L(',1)[0]
laurent=laurent.replace('ee.c(v)','ee.convert(v)').replace('1/a.v[0]','ee.one/a.v[0]')
laurent=laurent.replace('val23_b(a.v[0].norm()) if a else None','a.v[0] if a else None')
N=12
def v23(q):
    a,b=int(q.numerator),int(q.denominator);v=0
    if not a:return 100
    while a%23==0:a//=23;v+=1
    while b%23==0:b//=23;v-=1
    return v
def lift_X(x0,z,power):
    X=L(x0)
    h=ee.convert(s.diff(R,sx).subs({sx:ee.to_sympy(x0),sz:0}))
    assert is_unit(h)
    for j in range(power,N,power):
        X=X-L(evaluate(R,X,z).get(j)/h)*t**j
    assert not evaluate(R,X,z)
    return X
def evaluate(p,x,z):
    return sum(L(ee.convert(c))*x**i*z**j for (i,j),c in s.Poly(p,sx,sz).terms())
def lift_clock(root,S,P):
    y=L(root);n=min(S.hi,P.hi)
    d=2*root-S.get(0);assert is_unit(d)
    for j in range(1,n):
        y=y-L((y*y-S*y+P).get(j)/d)*t**j
    y=L(y.v,y.lo,n)
    assert not y*y-S*y+P
    return y

for power in (1,2):
    if power==1:
        ee=s.QQ; root=ee(0); x0=ee(4)/5
        def is_unit(q):return v23(q)==0
    else:
        w0=s.Symbol('w0');ee,root=liftfield(s.Poly(w0*w0+s.Rational(1,60),w0,domain=s.QQ))
        x0=ee(3)/4
        def is_unit(q):
            if not q or min(v23(a) for a in q.to_list())!=0:return False
            a,b=[s.QQ(0)]*(2-len(q.to_list()))+q.to_list()
            mod=lambda r:int(r.numerator)*pow(int(r.denominator),-1,23)%23
            return all((mod(a)*j+mod(b))%23 for j in (8,15))
    exec(laurent)
    t=L([ee.one],1,N);z=t**power; X=lift_X(x0,z,power)
    d=evaluate(D,X,z)
    S=(evaluate(U,X,z)/d).shift(1);P=(evaluate(V,X,z)/d).shift(2)
    a=lift_clock(root,S,P);b=S-a
    assert a.get(0)!=b.get(0) and not a*b-P
    a,b=a.shift(-1),b.shift(-1)
    if power==1:
        assert (a.lo,b.lo,a.v[0],b.v[0])==(1,-1,ee(17),-ee.one/60)
        expected=[(-2,-ee(625)/24576),(-2,-ee(1875)/65536)]
    else:
        assert (a.lo,b.lo,a.v[0],b.v[0])==(-1,-1,root,-root)
        expected=[(2,ee(20500)/9)]*2
    for (a,b),(i,v) in zip(((a,b),(b,a)),expected):
        c=[L(0),a,b,z,X]
        m,p,h,W=pair_data(c,prod)
        C=centered(c,L,m,p,prefix(c,L,m,p,W))
        assert C.lo==i and C.v[0]==v and is_unit(v)
        print("origin cluster power",power,"center term",i,ee.to_sympy(v),flush=True)
print("all finite nonunit geometry denominators excluded at 23",flush=True)
