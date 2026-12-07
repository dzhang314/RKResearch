"""Full characteristic-zero thirteen-abscissa exclusion; two exact split places."""
from itertools import permutations
import sympy as s
from flint import nmod_poly as Poly

X,Y,W,x,a,d=s.symbols("X Y W x a d")
D=lambda v:3*v**2-15*v+20
xY=Y*(Y-2)*(2*Y-5)/D(Y)
B=X**2*(X-2)**2/4
Q=X*(X-1)*(X-2)*(X-x)
J=s.integrate(Q,X)
q=-s.Rational(1,4)+(X-1)*(a*X+d)
G=X*(X-2)*(X-x)*q
I=lambda f,z:s.integrate(f,(X,0,z))
eqs=(x*D(x)*q.subs(X,2)+4*q.subs(X,x),
     I(G,Y)/Y**2,
     (J.subs(X,Y)*I(G,W)-G.subs(X,Y)*I(J,W))/W**2)
A=s.Matrix([[s.expand(g).coeff(a),s.expand(g).coeff(d),
             s.expand(g).subs({a:0,d:0})] for g in eqs])
assert all(s.cancel(t)==0 for t in A*s.Matrix([a,d,1])-s.Matrix(eqs))
det=s.factor(A.det().subs(x,xY))
H=s.Poly(s.cancel(det*28800*D(Y)**5/(Y**5*(W-Y)**2)),Y,W,domain=s.ZZ)
assert H.primitive()[0]==1 and H.degree_list()==(16,2) and H.coeff_monomial(Y**16*W**2)==288
assert s.cancel(det-Y**5*(W-Y)**2*H.as_expr()/(28800*D(Y)**5))==0
# Cramer, using just the first two equations; no denominator is presumed nonzero.
Aa,Ad,C=(A[:2,j] for j in range(3))
raw=Aa.row_join(Ad).det()
rawY=s.factor(raw.subs(x,xY))
av=s.factor(((-C).row_join(Ad).det()/raw).subs(x,xY))
dv=s.factor((Aa.row_join(-C).det()/raw).subs(x,xY))
assert all(s.cancel(t)==0 for t in A[:2,:].subs(x,xY)*s.Matrix([av,dv,1]))
pows=list(permutations(range(6)))
signs=[(-1)**sum(q>r for i,q in enumerate(k) for r in k[i+1:]) for k in pows]
fixed=132*X**5-330*X**4+300*X**3-120*X**2+20*X-1

def split_replay(p):
    assert s.isprime(p)
    var=Poly([0,1],p); one=Poly([1],p); zero=Poly([],p)
    ix=lambda n:pow(int(n)%p,-1,p)
    co=lambda u:int(s.numer(u))%p*ix(s.denom(u))%p
    def poly(f,v):
        return Poly([co(c) for c in reversed(s.Poly(f,v).all_coeffs())],p)
    def rational(f):
        u,v=s.cancel(f).as_numer_denom()
        return poly(u,Y),poly(v,Y)
    rational_inputs=[rational(f) for f in (xY,av,dv,rawY)]
    fixed_mod=poly(fixed,X)
    nodes=sorted(int(z) for z,m in fixed_mod.roots() if m==1)
    assert len(nodes)==5 and len(set(nodes))==5 and 0 not in nodes
    for w,t in permutations(nodes,2):
        ratio=t*ix(w)%p
        h=zero
        for (i,j),c in H.terms():h+=co(c)*pow(ratio,j,p)*var**(i+j)
        assert h.degree()==18 and int(h[18])==288*ratio**2%p
        def inv(u):
            g,v,_=u.xgcd(h)
            assert g==one and (v*u)%h==one
            return v%h
        def rat(r):return (r[0]*inv(r[1]))%h
        xx,aa,dd,gu=map(rat,rational_inputs)
        inv(gu)
        scale=w*inv(var)%h
        def mul(c,d):
            out=[zero for _ in range(len(c)+len(d)-1)]
            for i,v in enumerate(c):
                for j,z in enumerate(d):out[i+j]=(out[i+j]+v*z)%h
            return out
        # X-polynomials have coefficients in F_p[Y]/(h); entries stay reduced.
        q4=mul(mul([zero,one],[-one,one]),mul([-2*one,one],[-xx,one]))
        j=[zero]+[v*ix(i+1)%h for i,v in enumerate(q4)]
        q2=[-dd-one*ix(4),(dd-aa)%h,aa]
        g=mul(mul([zero,one],[-2*one,one]),mul([-xx,one],q2))
        m2=mul(mul([zero,zero,one],mul([-2*one,one],[-2*one,one])),
               mul([-xx,one],[-xx,one]))
        m2=[v*ix(4)%h for v in m2]
        f=[zero]+[int(fixed.expand().coeff(X,i-1))*scale**i%h for i in range(1,7)]
        cols=[(L+[zero]*(7-len(L)))[1:7] for L in (j,[zero]+j,g,[zero]+g,m2,f)]
        ans=zero
        for idx,sgn in zip(pows,signs):
            term=one
            for i,k in enumerate(idx):
                term=term*cols[i][k]%h
                if not term:break
            ans=(ans+sgn*term)%h
        inv(ans)
    print(f"{p}: five distinct nonzero fixed residues {nodes}; all 20 degree-18 quotients retain full degree; every Cramer guard and all 20 marker determinants are units.")

print("Exact rank and two original fixed-row equations give the primitive integer bidegree (16,2) gate with top coefficient 288.")
split_replay(1321)
split_replay(10000019)
print("Characteristic-zero exclusion for the complete neutral head-one single-clock-second-adjoint M=13 chart; unrestricted real ERK12 remains 19--20.")
