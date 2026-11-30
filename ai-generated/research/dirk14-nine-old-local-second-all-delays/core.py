"""Later-first D2, short zero-pooled repeat, 10-site ordinary core."""
from sympy import Poly, QQ, Rational, resultant, sqrt, symbols
from sympy.polys.fields import field
from sympy.polys.rings import ring
def J(f):
    return R.from_dict({(e[0]+1,): c/(e[0]+1) for e,c in f.items()})
def V(f,t):
    return R(f).evaluate(Y,t) if t else R(f).get((0,),o)
def MM(xs):
    q=R.one
    for a in xs:q*=Y-a
    return q
def fit(xs,ps):
    m=MM(xs)
    q=R.zero
    for a,p in zip(xs,ps):
        T=m.exquo(Y-a)
        v=V(T,a)
        q+=T*(p/v)
    return q
def row(xs,reads):
    m=MM(xs)
    a=[]
    for t in xs:
        L=m.exquo(Y-t)/V(m.exquo(Y-t),t)
        a.append(sum((c*reads[e[0]] for e,c in L.items()),o))
    return a
def read(row,xs,j):
    return sum((a*(t**j if j else i) for a,t in zip(row,xs)),o)
def marked(row,xs,p,j):
    return sum((a*w*(t**j if j else i) for a,w,t in zip(row,p,xs)),o)
def T(f,L):
    return sum((f.get((j,),o)*L[j-2] for j in range(2,len(L)+2)),R.zero)
def get(f,k):
    return f.get((k,),o)

def prepare():
    xs=[o,r,u]
    hr=r**3/6
    hu=u**3*(u-2*r)/(6*(r-2*u))
    p=[o,hr,hu]
    L=[R.one,R(3*r/2)]
    aa=[row(xs[:2],[r,r*r/2]),row(xs,[u,u*u/2,u**3/3+hu])]
    assert all(not (read(aa[i],xs,3)-x**4/4-h*V(L[1],x))
               for i,(x,h) in enumerate(zip(xs[1:],p[1:])))
    L.append(fit([r,u],[(read(ai,xs,4)-x**5/5)/h for ai,x,h in zip(aa,xs[1:],p[1:])]))
    Q=[fit([r,u],[marked(a,xs,p,0)/h for a,h in zip(aa,p[1:])])]
    P=fit(xs,p); M=MM(xs)
    S=T(M,L); S1=T(Y*M,L); D=S1-Y*S; N=J(J(M)); U=Q[0]-T(P,L)
    A=J(M)*D+N*S
    E=M*D*(N*U-D*J(P))-A*(N-D*P)
    return xs,p,L,aa,Q,P,M,S,D,N,U,A,E

def amp_z():
    d0=r*r-4*r*u+u*u
    return -r**3*u**3*(r+u)**2*(2*r-u)*(5*r*r-14*r*u+5*u*u)/(6*d0**4)

def generic():
    global F,r,u,R,Y,o,i
    F,r,u=field('r,u',QQ)
    R,Y=ring('Y',F)
    o,i=F.zero,F.one
    xs,p,L,aa,Q,P,M,S,D,N,U,A,E=prepare()
    d0=r*r-4*r*u+u*u
    assert E.exquo(Y**2*M*M)==-(Y*d0+r*u*(r+u))**2/(200*(r-2*u)*(2*r-u)**2)
    assert D==-((4*r*r-13*r*u+4*u*u)*Y+r*u*(r+u))/(10*(2*r-u))
    assert N==Y**3*(3*Y**2-5*(r+u)*Y+10*r*u)/60
    det=F.from_expr(resultant(D.as_expr(),N.exquo(Y**3).as_expr(),Y.as_expr()))
    assert det==3*r*u*(2*r-5*u)*(5*r-2*u)*(r*r-3*r*u+u*u)/(1000*(2*r-u)**2)
    t,x=symbols("t x")
    dn=D.as_expr().subs({r.as_expr():t,u.as_expr():1,Y.as_expr():x})
    nn=N.exquo(Y**3).as_expr().subs({r.as_expr():t,u.as_expr():1,Y.as_expr():x})
    for q,expected in ((Rational(5,2),Rational(5,2)),(Rational(2,5),1)):
        assert Poly(dn.subs(t,q),x).gcd(Poly(nn.subs(t,q),x)).monic().as_expr()==x-expected

    z=-r*u*(r+u)/d0
    hz=amp_z()
    assert V(A,z)==o and V(D,z)*hz==V(N,z)
    az=row(xs,[z,z*z/2,z**3/3+hz])
    s2=xs+[z]; p2=p+[hz]; a2=aa+[az]
    L.append(fit([r,u,z],[(read(a,s2,5)-x**6/6)/h for a,x,h in zip(a2,s2[1:],p2[1:])]))
    Q.append(fit([r,u,z],[marked(a,s2,p2,1)/h for a,h in zip(a2,p2[1:])]))
    P=fit(s2,p2);M=MM(s2)
    U=Q[0]-T(P,L)
    F0=J(P)
    B=(P*U-F0).exquo(M)
    assert B==R(-r*u*(r+u)*(r*r-r*u+u*u)/(8*(r-2*u)**2*(2*r-u)*d0))
    S=T(M,L)
    primitive_gate=(U*J(M)+F0*S).exquo(M)
    assert primitive_gate==Y*(Y*d0+r*u*(r+u))/(10*(r-2*u)*(2*r-u))

def singular():
    global F,r,u,R,Y,o,i
    for tau in ((3+sqrt(5))/2,(3-sqrt(5))/2):
        K=QQ.algebraic_field(tau)
        F,u=field('u',K)
        r=F.ground_new(K.from_sympy(tau))*u
        R,Y=ring('Y',F)
        o,i=F.zero,F.one
        xs,p,L,aa,Q,P,M,S,D,N,U,A,E=prepare()
        z=r+u
        assert not V(D,z) and not V(N,z)
        assert not (V(S,z)-(r-2*u)/2)
        h=Y
        defect=h*V(U,z)-V(J(P),z) - (V(J(M),z)+h*V(S,z))*(h-V(P,z))/V(M,z)
        assert not (defect+(V(J(M),z)+h*V(S,z))**2/(V(M,z)*V(S,z)))
        assert not (V(J(M),z)+amp_z()*V(S,z))

if __name__=="__main__":
    generic()
    singular()
    print("exact first proper square, all singular ratio fields, and fourth-row collision polynomial")
