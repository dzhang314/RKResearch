
# Execute after the pinned adjacent-double collision checker setup only.
# No adjacent-double hypothesis is used by the shared pair/center polynomials.
from sympy.polys.fields import field
X,Z,A0,B0,u=s.symbols("X Z S V u")
F=mul([0,1],mul([-X,1],[B0,-A0,1]))
I0=sum(a*s.Rational(1,i+1) for i,a in enumerate(F))
I1=sum(a*s.Rational(1,i+2) for i,a in enumerate(F))
CQ=mul(mul([1,-X],[1,-X]),[1,-A0,B0])
Q=s.expand(sum((720//factorial(i))*CQ[6-i]*s.prod(u+j for j in range(2,i))
               for i in range(2,7)))
H=s.cancel((Q-Q.subs(u,0))/u)
E0=s.expand(60*(I1-Z*I0))
E1=s.expand(s.cancel((1-Z)**3*(H.subs(u,(X-Z)/(1-Z))-720*(I0-I1))))
e,f=[s.expand(w).coeff(A0) for w in (E0,E1)]
g,h=[s.expand(w).coeff(B0) for w in (E0,E1)]
c,d=[w.subs({A0:0,B0:0}) for w in (E0,E1)]
Delta=s.expand(e*h-f*g);NS=s.expand(g*d-h*c);NV=s.expand(f*c-e*d)
cubics=(20*X**3+40*X**2-63*X+18,50*X**3-45*X**2+5*X+3)
P0=s.Poly(s.resultant(Delta,NS,Z),X,domain=s.QQ)
P1=s.Poly(s.resultant(Delta,NV,Z),X,domain=s.QQ)
assert P0.gcd(P1).monic()==s.Poly(X**4*(X-1)**15*cubics[0]*cubics[1],X,domain=s.QQ).monic()
assert s.expand(Delta.subs(X,s.Rational(1,2))+15*(Z-1)**3)==0

H0=env['H'].exquo(co)
PAIR='Pi=[1]\n'+'\n'.join(v for v in circuit.split("eco=[1]")[0].splitlines() if not v.startswith('print('))
def evaluate(f,E,c):
    powers=[]
    for i,u in enumerate(c):
        l=[E(1)]
        for _ in range(max(k[i] for k in f)):l.append(l[-1]*u)
        powers.append(l)
    return sum(int(v)*powers[0][i]*powers[1][j]*powers[2][k]*powers[3][l]
               for (i,j,k,l),v in f.items())

def branch_run(K,x,z,S,V):
    E,pr=quadratic(K,S,V)
    a,b,z,x=E(0,1),E(S,-1),E(z),E(x)
    c=[E(0),a,b,z,x]
    ctx=dict(cs=c,lam=E(1),mul=mul,factorial=factorial)
    exec(PAIR,ctx)
    p,U,J=ctx['p'],ctx['U'],ctx['J']
    h0=evaluate(H0,E,c[1:])
    C=evaluate(CM,E,c[1:])
    q=[E(0)]*5
    ec=mul(mul([E(1),-x],[E(1),-z]),[E(1),-a-b,a*b])
    for i in range(2,7):
        w=[(720//factorial(i))*ec[6-i]]
        for j in range(2,i):w=mul(w,[j,1])
        for j,v in enumerate(w):q[j]+=v
    assert not q[0]
    wxz=p*(U-ctx['dif'](3,4)**2)+h0*(z+x-a)
    pix=pr(x-i for i in c[:4]);piz=pr(z-i for i in c[:3]+c[4:])
    f0=10*p*piz*(x-z)*q[1]
    f1=(1-z)*((x-z)**2*wxz+10*p*pix*q[1]-120*p*pix*J[3]*(1-z))
    G=sum(q[i+1]*(-f0)**i*f1**(3-i) for i in range(4))
    def nm(a):
        b=a.norm()
        return getattr(b,"numer",b)
    cn,gn=nm(C),nm(G)
    gd=nm(p).gcd(nm(h0)).monic()
    gg=cn.gcd(gn).monic()
    return gd,gg,(cn.degree(),gn.degree())

for i,t in enumerate(cubics):
    K,x0=liftfield(s.Poly(t,X,domain=s.QQ))
    z0=K(19)/12-13*x0/9-5*x0*x0/9 if i==0 else K(1)-5*x0*x0/3+2*x0/3
    def spec(p):
        return s.Poly.from_dict({(j,):sum(K.convert(v)*x0**k for (k,),v in
            s.Poly(q,X,domain=s.QQ).terms()) for (j,),q in s.Poly(p,Z).terms()},Z,domain=K)
    gZ=spec(Delta).gcd(spec(NS)).gcd(spec(NV)).monic()
    assert gZ.degree()==1 and -gZ.rep.nth(0)==z0 and z0 and z0!=x0 and z0!=K(1)
    e0,g0,c0=[spec(q).rep.eval(z0) for q in (e,g,c)]
    assert g0
    K1,S=ring('T',K)
    gd,gg,degs=branch_run(K1,K1(x0),K1(z0),S,-(K1(e0)*S+K1(c0))/g0)
    assert gd==K1.one and gg==K1.one and degs==(4,17)
    print("singular cubic",i+1,"pivot canceled, coprime center/bridge degrees",degs,flush=True)

K,z=field("Z",s.QQ);x=K(1)/2
S=K.from_expr(s.cancel((NS/Delta).subs(X,s.Rational(1,2))))
V=K.from_expr(s.cancel((NV/Delta).subs(X,s.Rational(1,2))))
gd,gg,degs=branch_run(K,x,z,S,V)
assert gd and gg
for q in (gd,gg):
    while not q.rem(z.numer-1):q=q.exquo(z.numer-1)
    assert q==1
print("repeated half-clock, center/bridge degrees",degs,"all non-z=1 candidates excluded",flush=True)
