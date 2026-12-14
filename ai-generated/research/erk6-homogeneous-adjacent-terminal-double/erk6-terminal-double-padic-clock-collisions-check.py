
# After the pinned singleton-1 and V5 symbolic prefixes.
# FINITE_GEOMETRY_SOURCE, MOD23_SOURCE and INFINITY_SOURCE are the sealed texts.
exec(FINITE_GEOMETRY_SOURCE.split('def tail_cubic',1)[0])
D0,U0,V0=D,U,V
P,aa,bb,zz,xx=ring('a,b,z,x',s.QQ)
env=dict(cs=[0,aa,bb,zz,xx],lam=P.one,mul=mul,factorial=factorial)
circuit=MOD23_SOURCE.split('\nPi=[1]\n',1)[1].split('\nearly_p=p',1)[0]
exec('Pi=[1]\n'+'\n'.join(v for v in circuit.splitlines() if not v.startswith('print(')),env)
co=aa*bb*(aa-bb)
assert env['H'].exquo(co)
CM=env['CU'].exquo(co**2*bb*zz*(aa-bb)*(aa-zz)**2*(aa-xx)*(bb-zz))
GM=env['GL'].exquo(co**2*bb*zz*(aa-zz)**2*(aa-xx)*(zz-xx)**2)
assert all(int(w)==w for w in [*CM.values(),*GM.values()])

def polydivide(a,b,exact=False):
    a=a.copy();zero=b[-1]*0
    q=[zero]*max(0,len(a)-len(b)+1)
    while a and len(a)>=len(b):
        k=len(a)-len(b);q[k]=a[-1]/b[-1]
        for i,v in enumerate(b):a[k+i]-=q[k]*v
        trim(a)
    if exact:assert not a
    return trim(q),a

def inverse(a,b):
    zero=b[-1]*0
    h,k=[],[zero+1];u,v=b,a
    while v:
        q,r=polydivide(u,v)
        q=mul(q,k) if q and k else []
        h=h+[zero]*max(0,len(q)-len(h))
        for i,w in enumerate(q):h[i]-=w
        u,v=v,r;h,k=k,trim(h)
    assert len(u)==1
    return rem([v/u[0] for v in h],b)

def both(E,cl):
    pp=[]
    for i,t in enumerate(cl):
        p=[E(1)]
        for j in range(max(max(k[i] for k in F) for F in (CM,GM))):p.append(p[-1]*t)
        pp.append(p)
    return [sum(int(v)*pp[0][a]*pp[1][b]*pp[2][z]*pp[3][x]
                for (a,b,z,x),v in f.items()) for f in (CM,GM)]

K0=s.GF(23)
Rp=s.Poly(R,sz,domain=K0.poly_ring(sx))
chart=[
    ('x=0',sx,0,(6,6,0)),
    ('z=0',sz,0,(11,4,1)),
    ('z=x',sz-sx,0,(17,5,0)),
    ('a or b =0',V0,1,(34,5,2)),
    ('a or b =z',D0*sz**2-U0*sz+V0,2,(56,3,2)),
    ('a or b =x',D0*sx**2-U0*sx+V0,3,(42,5,0)),
    ('a=b',U0**2-4*D0*V0,4,(68,4,1)),
]
for label,H,case,(projected,retained,expected) in chart:
    proj=s.Poly(Rp.resultant(s.Poly(H,sz,domain=Rp.domain)),sx,modulus=23)
    assert proj.degree()==projected
    count=survivors=0
    for f,_ in proj.factor_list()[1]:
        f=f.monic(); assert f.is_irreducible
        K=FiniteExtension(f);X=K.generator
        g=gcd(put(R,K,X),put(H,K,X));Dcoeff=put(D0,K,X)
        while len(g)>1:
            d=gcd(g,Dcoeff);assert d
            if len(d)==1:break
            g=polydivide(g,d,True)[0]
        if len(g)<=1:continue
        count+=len(g)-1
        F,Z=quotient(K,g); ID=F(inverse(rem(Dcoeff,g),g))
        assert not (F(rem(Dcoeff,g))*ID-1).a
        ss0=F(rem(put(U0,K,X),g))*ID;pp0=F(rem(put(V0,K,X),g))*ID
        if case==0:
            E,_=quadratic(F,ss0,pp0)
            rows=[(E,E(0,1),E(ss0,-1),E(Z),E(F(X)))]
        else:
            q=[F(0),F(0),Z,F(X),ss0*F(K(1)/2)][case];u=ss0-q
            rows=[(F,q,u,Z,F(X))]
            if case<4:rows.append((F,u,q,Z,F(X)))
        for E,*cl in rows:
            C,G=both(E,cl)
            if not case:C,G=C.norm(),G.norm()
            left=gcd(g,gcd(C.a,G.a))
            if len(left)>1:
                assert f.as_expr()==sx+3 and left==[K(0),K(1)]
                assert not put(U0,K,X)[0] and not put(V0,K,X)[0]
                survivors+=1
    assert (count,survivors)==(retained,expected)
    print(label,'unit-D z-degree sum',count,'orientation survivors over (5/6,0)',survivors,flush=True)

# Use the same checked Laurent routines as the finite-geometry replay.
exec('# Reuse the preceding'+FINITE_GEOMETRY_SOURCE.split('# Reuse the preceding',1)[1]
     .split('for power in (1,2):',1)[0])
D,U,V=D0,U0,V0
w0=s.Symbol('w0');ee,root=liftfield(s.Poly(w0*w0-s.Rational(369,50),w0,domain=s.QQ))
x0=ee(5)/6
def is_unit(q):
    if not q or min(v23(a) for a in q.to_list())!=0:return False
    a,b=[s.QQ(0)]*(2-len(q.to_list()))+q.to_list()
    mod=lambda r:int(r.numerator)*pow(int(r.denominator),-1,23)%23
    return all((mod(a)*j+mod(b))%23 for j in (12,11))
exec(laurent)
t=L([ee.one],1,N); z=t*t; X=lift_X(x0,z,2)
assert X.get(2)==-ee(41)/30
d=evaluate(D,X,z)
S=(evaluate(U,X,z)/d).shift(-1);P=(evaluate(V,X,z)/d).shift(-2)
a=lift_clock(root,S,P);b=S-a
assert a.get(0)==root and b.get(0)==-root and not a*b-P
a,b=a.shift(1),b.shift(1)
for (a,b),q in zip(((a,b),(b,a)),(root,-root)):
    c=[L(0),a,b,z,X]
    m,p,h,W=pair_data(c,prod)
    C=centered(c,L,m,p,prefix(c,L,m,p,W))
    assert C.lo==-7 and C.v[0]==-28*q/136161 and is_unit(C.v[0])
    print('sole origin-cluster survivor: center coefficient',C.lo,ee.to_sympy(C.v[0]),flush=True)
print('all five distinct clocks have distinct residues at 23')
