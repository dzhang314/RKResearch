"""Two genuinely rough twin pools; small characteristic-zero chronological fourth gates."""
import sympy as S

Y=S.Symbol("Y")
o,z=S.Integer(1),S.Integer(0)
q=S.Rational

def early(s,a,dp,ds,b,E,F,alpha,kappa):
    # Raw 0,a,p1,s1,p2,s2: interlaced distinct physical slots.
    da=-a*a/2
    A=(dp+o/2)/a
    B=(s*s/2+ds-b)/a
    Y0=[z,a,o,s,o,s]
    d0=[z,da,dp,ds,-dp,-ds]
    G=[[],[a],[1-A,A],[s-B-b,B,b]]
    assert s not in (0,1) and 0 not in (dp,ds,alpha,a)
    dot=lambda w,v:sum(wj*vj for wj,vj in zip(w,v))
    def profile(r,i):
        y=Y0[i]
        return [dot(r,[c*c for c in Y0])-y*y*y/3,dot(r,d0)]
    def low(n):
        ys=Y0[:n]
        return S.Matrix([[o]*n,ys,[v*v for v in ys],d0[:n]])
    e1,f1=profile(G[2],2)
    f0=low(4)
    g=tuple(f0.inv()*S.Matrix([o,o/2-dp,o/3+2*E-e1,2*F-f1]))
    G.append(g)
    e2,f2=profile(G[3],3)
    g=tuple(f0.inv()*(S.Matrix([s,s*s/2-ds,s**3/3+2*E/alpha-e2,2*F/alpha-f2])
                      -kappa*low(5)[:,4]))+(kappa,)
    G.append(g)
    assert all(sum(row)==Y0[i] for i,row in enumerate(G))
    assert all(dot(row,Y0)-Y0[i]**2/2==d0[i]for i,row in enumerate(G))
    ef=[profile(v,i)for i,v in enumerate(G)]
    assert [(ef[2][j]+ef[4][j])/2 for j in (0,1)]==[E,F]
    assert [(ef[3][j]+ef[5][j])/2 for j in (0,1)]==[E/alpha,F/alpha]
    def read(y,d,e,f):
        return S.Matrix([o,y,y*y,d,y**3,y*d,e,f])
    L=S.Matrix.hstack(*(read(yy,dd,ee,ff)for yy,dd,(ee,ff) in zip(Y0,d0,ef)))
    assert L.rank()==6
    K=L.T.nullspace()
    assert len(K)==2 and all(h[0]==0 for h in K)
    nom=lambda y:S.Matrix([y,y*y/2,y**3/3,z,y**4/4,z,z,z])
    full=lambda row:L[:,:len(row)]*S.Matrix(row)
    r0=(full(G[2])+full(G[4]))/2-nom(o)
    r1=((full(G[3])+full(G[5]))/2-nom(s))*alpha
    assert list(r0[:4])==list(r1[:4])==[z,z,E,F]
    c=lambda y:((y-s)*r0+(1-y)*r1)/(1-s)
    R=[S.expand((h.dot(nom(Y)))/Y**2) for h in K]
    P=[S.expand(-h.dot(c(Y)))for h in K]
    n=S.expand(R[0]*P[1]-R[1]*P[0])
    f,rem=S.div(n,(Y-1)*(Y-s),Y)
    assert rem==0 and S.degree(f,Y)==1
    u=S.solve(f,Y)[0]
    assert u not in (0,1,s)
    def ratio(y,kers):
        b=[h.dot(nom(y)) for h in kers];a=[-h.dot(c(y))for h in kers]
        v=next(x/d for x,d in zip(a,b)if d)
        assert v and all(x==d*v for x,d in zip(a,b))
        return v
    beta=ratio(u,K)
    def append(y,gamma,M):
        prod=nom(y)+c(y)/gamma
        sols=M.gauss_jordan_solve(prod)[0]
        assert not sols.free_symbols
        return sols,read(y,z,E/gamma,F/gamma)
    g,L0=append(u,beta,L)
    G.append(tuple(g))
    L=S.Matrix.hstack(L,L0)
    assert L.rank()==7
    K2=L.T.nullspace()
    def after(t):
        assert t not in (0,1,s,u)
        gamma=ratio(t,K2)
        g,Lt=append(t,gamma,L)
        Ln=S.Matrix.hstack(L,Lt)
        assert Ln.det()!=0
        return gamma,[*G,tuple(g)],Ln,c,nom,tuple([z,a,o,s,o,s,u,t])
    return u,beta,after,(L,P,R,f)

def nodes(s,u,t,alpha,beta,gamma):
    E=S.prod(Y-y for y in (o,s,u,t))
    q0=S.div(E,Y-o,Y)[0]
    pol=[S.div(E,Y-y,Y)[0]-rat*q0 for y,rat in zip((s,u,t),(alpha,beta,gamma))]
    M=S.Matrix([[S.Poly(f,Y).nth(i)for i in range(6)]for f in [*pol,E,Y*E]])
    ns=M.nullspace()
    assert len(ns)==1
    mom=ns[0]
    P=[cj*m for cj,m in zip((-1,20,-120,300,-330,132),mom)]
    GG=S.Matrix([[-q(1,(i+j+2)*(i+j+3))for j in range(5)]for i in range(5)])
    inverse=GG.inv()
    banks=[[inverse[j,i]*mom[i]for i in range(5)]for j in range(5)]
    def W(x,lift=lambda t:t):
        c=[sum(lift(v)*x**i for i,v in enumerate(row))for row in banks]
        assert (0 not in c[4]) if hasattr(c[4],"contains") else (c[4]!=0)
        return [v/c[4]for v in c]
    return P,W
