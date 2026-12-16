"""Exact split guard for two distinct causal cubic-active pairs in the nine-row tail."""
from itertools import permutations
from math import prod

p = 1237
proper = [184, 435, 507, 731, 803, 1054]
D = [1, -27, 225, -825, 1485, -1287, 429]

def hull(sites):
    f = [1]
    for t in sites:
        f = [(-t*(f[i] if i<len(f) else 0)+(f[i-1] if i else 0)) % p
             for i in range(len(f)+1)]
    return f

def at(f, t):
    z = 0
    for a in reversed(f):
        z = (z*t+a) % p
    return z

def integral(f, t):
    return sum(a*pow(j+1,-1,p)*pow(t,j+1,p) for j,a in enumerate(f)) % p

def dot(a,b):
    return sum(x*y for x,y in zip(a,b)) % p

def eliminate(M, rhs=()):
    n = len(M)
    A = [[x%p for x in r] + [v[j]%p for v in rhs] for j,r in enumerate(M)]
    d = 1
    for j in range(n):
        i = next((i for i in range(j,n) if A[i][j]), None)
        if i is None:
            return 0, ()
        if i != j:
            A[i],A[j],d = A[j],A[i],-d
        a = A[j][j]
        d = d*a % p
        if rhs:
            inverse = pow(a,-1,p)
            A[j] = [u*inverse%p for u in A[j]]
        for i in (range(n) if rhs else range(j+1,n)):
            if i==j:
                continue
            a = A[i][j]*(1 if rhs else pow(A[j][j],-1,p)) % p
            for k in range(j,n+len(rhs)):
                A[i][k] = (A[i][k]-a*A[j][k])%p
    return d, tuple([[row[n+j] for row in A] for j in range(len(rhs))])

assert len(set(proper)|{0,1})==8
assert [429*x%p for x in hull(proper)]==[x%p for x in D]

counts = [0,0,0]
products = [1,1,1,1,1]
for h,r in permutations(proper,2):
    shared = [1]+[x for x in proper if x not in (h,r)]
    nodes = [0,r]+shared
    Hxi = {x:hull([t for t in nodes if t!=x]) for x in nodes}
    invd = {x:pow(at(f,x),-1,p) for x,f in Hxi.items()}
    weight = {x:integral(f,r)*invd[x]%p for x,f in Hxi.items()}
    probe = {x:[weight[x],x*weight[x]%p,invd[x]] for x in shared}
    for u,v in permutations(shared,2):
        for w in [t for t in shared if t not in (u,v)]:
            xs = [0,u,v,w]
            cards = [hull([t for t in xs if t!=x]) for x in xs]
            aw = [integral(f,w)*pow(at(f,x),-1,p)%p for x,f in zip(xs,cards)]
            assert aw[1] and aw[2], (h,r,u,v,w)
            d1 = pow(u,3,p)*pow(6,-1,p)%p
            d2 = (-aw[1]*d1*pow(aw[2],-1,p))%p
            ds = [0,d1,d2,0]
            cds = [0,u*d1%p,v*d2%p,0]
            Kw = dot(aw,cds)
            Ew = (dot(aw,[pow(t,4,p) for t in xs])-pow(w,5,p)*pow(5,-1,p))%p
            counts[0]+=1
            products[0]=products[0]*aw[1]*aw[2]%p
            for x in [t for t in shared if t!=w]:
                xs2 = xs+[x]
                Mx = [[pow(t,j,p) for t in xs2] for j in range(4)]+[ds+[0]]
                Rx = [pow(x,j+1,p)*pow(j+1,-1,p)%p for j in range(4)]+[0]
                bxdet,X = eliminate(Mx,[Rx])
                assert bxdet, (h,r,u,v,w,x)
                ax = X[0]
                Kx = dot(ax,cds+[0])
                Ex = (dot(ax,[pow(t,4,p) for t in xs2])-pow(x,5,p)*pow(5,-1,p))%p
                later = [t for t in shared if t not in (w,x)]
                M = [[probe[t][i] for t in later] for i in range(3)]
                RK = [(-probe[w][i]*Kw-probe[x][i]*Kx)%p for i in range(3)]
                RE = [(-probe[w][i]*Ew-probe[x][i]*Ex)%p for i in range(3)]
                dp, values = eliminate(M,[RK,RE])
                assert dp, (h,r,u,v,w,x)
                K,E = values
                counts[1]+=1
                products[1]=products[1]*bxdet%p
                products[2]=products[2]*dp%p
                for y,Ky,Ey in zip(later,K,E):
                    xs3 = xs2+[y]
                    My = [[pow(t,j,p) for t in xs3] for j in range(4)]
                    My += [ds+[0,0],cds+[0,0],[pow(t,4,p) for t in xs3]]
                    Ry = [pow(y,j+1,p)*pow(j+1,-1,p)%p for j in range(4)]
                    Ry += [0,Ky,(Ey+pow(y,5,p)*pow(5,-1,p))%p]
                    aug, _ = eliminate([row+[v] for row,v in zip(My,Ry)])
                    assert aug, (h,r,u,v,w,x,y)
                    counts[2]+=1
                    products[3]=products[3]*aug%p
assert counts == [1800,7200,21600]
products[4] = prod(products[:4])%p
assert products == [120, 177, 1128, 967, 1227]
print("counts and products:", counts, products)


"""Ordered split residue checks for the zero-cubic companion preimage."""
from itertools import permutations

p=1237
proper=[184,435,507,731,803,1054]
D=[1,-27,225,-825,1485,-1287,429]
def hull(points):
    f=[1]
    for x in points:
        f=[((f[j-1] if j else 0)-x*(f[j] if j<len(f) else 0))%p
           for j in range(len(f)+1)]
    return f
def at(f,x):
    a=0
    for k in reversed(f): a=(a*x+k)%p
    return a
def integral(f,x):
    return sum(v*pow(j+1,-1,p)*pow(x,j+1,p) for j,v in enumerate(f))%p
def solve(A,rhs):
    n=len(A)
    B=[[x%p for x in row]+[w%p] for row,w in zip(A,rhs)]
    for j in range(n):
        i=next(i for i in range(j,n) if B[i][j])
        B[i],B[j]=B[j],B[i]
        z=pow(B[j][j],-1,p)
        B[j]=[x*z%p for x in B[j]]
        for i in range(n):
            if i!=j:
                z=B[i][j]
                B[i]=[(x-z*y)%p for x,y in zip(B[i],B[j])]
    return [row[-1] for row in B]

assert len(set(proper)|{0,1})==8
assert [429*x%p for x in hull(proper)]==[x%p for x in D]
products=[1,1]
counts=[0,0]
for h,r in permutations(proper,2):
    shared=[1]+[x for x in proper if x not in (h,r)]
    geom=[0,r]+shared
    Hxi={x:hull([t for t in geom if t!=x]) for x in shared}
    Hp={x:at(f,x) for x,f in Hxi.items()}
    U={x:integral(f,r) for x,f in Hxi.items()}
    M=list(zip(*[[1,x,U[x],x*U[x],x*x*U[x]] for x in shared]))
    responses={t:dict(zip(shared,solve(M,[0,0,1,t,t*t]))) for t in shared}
    for u,v in permutations(shared,2):
        assert (2*u-v)%p
        Zv=-v**3*pow(6*u*(u-v)%p,-1,p)%p
        Xv=Zv*pow(Hp[v],-1,p)%p
        for w in [x for x in shared if x!=v]:
            Zw=w**3*(2*v-w)*pow(6*u*(u-v)*(v-2*w)%p,-1,p)%p
            Xw=Zw*pow(Hp[w],-1,p)%p
            for t in [x for x in shared if x!=u]:
                g=responses[t]
                if t not in (v,w):
                    z=(Zw*Hp[v]*g[v]-Zv*Hp[w]*g[w])%p
                    assert z
                    counts[0]+=1
                    products[0]=products[0]*z%p
                else:
                    mu=t
                    nu=w if t==v else v
                    Xmu=Xv if t==v else Xw
                    Xnu=Xw if t==v else Xv
                    B=g[nu]; K=Xmu*B-Xnu*g[mu]; F=-Xnu-U[mu]*K
                    z=B*K*F%p
                    assert z
                    counts[1]+=1
                    products[1]=products[1]*z%p
assert counts==[5400,4200] and products==[852,306]
print("cross-ratio exclusion and spare raw tap checks:", counts, products)


"""Independent exact affine-tail replay. No tableau search or floating point."""
from itertools import permutations
from math import isqrt, prod

p = 100279
proper = [26138, 39768, 49844, 50436, 60512, 74142]
D = [1, -27, 225, -825, 1485, -1287, 429]
assert all(p % k for k in range(2, isqrt(p)+1))

def inv(x): return pow(x%p, -1, p)

def hull(xs):
    f = [1]
    for x in xs:
        f = [(-x*(f[j] if j < len(f) else 0) + (f[j-1] if j else 0)) % p
             for j in range(len(f)+1)]
    return f

def at(f,x):
    z = 0
    for v in reversed(f): z = (z*x+v)%p
    return z

def J(f): return [0]+[v*inv(i+1)%p for i,v in enumerate(f)]

def card(xs):
    ret = []
    for x in xs:
        f = hull([t for t in xs if t != x])
        q = inv(at(f,x))
        ret.append([v*q%p for v in f])
    return ret

def dot(u,v): return sum(a*b for a,b in zip(u,v))%p

def elim(M, b=None):
    n = len(M)
    A = [[z%p for z in row]+([] if b is None else [b[i]%p])
         for i,row in enumerate(M)]
    d = 1
    for j in range(n):
        i = next((i for i in range(j,n) if A[i][j]), None)
        if i is None: return 0, None
        if i != j:
            A[i],A[j],d = A[j],A[i],-d
        a = A[j][j]
        d = d*a%p
        q = inv(a)
        if b is None:
            for i in range(j+1,n):
                z = A[i][j]*q%p
                for k in range(j,n):
                    A[i][k]=(A[i][k]-z*A[j][k])%p
        else:
            A[j] = [v*q%p for v in A[j]]
            for i in range(n):
                if i != j:
                    z = A[i][j]
                    A[i]=[(v-z*w)%p for v,w in zip(A[i],A[j])]
    return d, None if b is None else [row[-1] for row in A]

assert len(set(proper)|{0,1}) == 8
assert [429*x%p for x in hull(proper)] == [x%p for x in D]
counts=[0,0,0]
products=[1,1,1]
for h,R in permutations(proper,2):
    shared=[1]+[x for x in proper if x not in (h,R)]
    geom=[0,R]+shared
    Hx={x:hull([y for y in geom if y!=x]) for x in geom}
    Hp={x:at(f,x) for x,f in Hx.items()}
    U={x:at(J(f),R) for x,f in Hx.items()}
    omega={x:U[x]*inv(Hp[x])%p for x in geom}
    kappa=omega[R]*U[R]%p
    assert kappa and all(omega[x] for x in shared)
    P=list(zip(*[[1,x,U[x],x*U[x],x*x*U[x]] for x in shared]))
    G={}
    for mu in shared:
        d,g=elim(P,[0,0,1,mu,mu*mu])
        assert d
        G[mu]=dict(zip(shared,g))
    for u,v in permutations(shared,2):
        alpha=u*(u-v)*(2*u-v)*inv(2)%p
        assert alpha
        Zv=-v**3*inv(6*u*(u-v))%p
        for w in [t for t in shared if t!=v]:
            Zw=w**3*(2*v-w)*inv(6*u*(u-v)*(v-2*w))%p
            for mu in [x for x in (v,w) if x!=u]:
                nu = w if mu==v else v
                A_mu = (Zv if mu==v else Zw)*inv(Hp[mu])%p
                A_nu = (Zw if mu==v else Zv)*inv(Hp[nu])%p
                L=A_nu*inv(G[mu][nu])%p
                K=(A_mu-L*G[mu][mu])%p
                theta=(-L-U[mu]*K)%p
                zeta=-kappa*K%p
                assert theta and zeta
                Zshared={x:Hp[x]*(L*G[mu][x]+(K if x==mu else 0))%p for x in shared}
                assert Zshared[v]==Zv and Zshared[w]==Zw
                row2=[at(J(f),v) for f in card([0,u,v])]
                row3=[(at(J(f),w)-Zw*at(f,u))%p for f in card([0,v,w])]
                for suffix in permutations([x for x in shared if x not in (v,w)]):
                    anchors=[0,v,w,suffix[0]]
                    Ls=card(anchors)
                    primitives=[J(f) for f in Ls]
                    for t in range(5,8):
                        c=[0,u,v,w,*suffix,R]; c.insert(t,mu)
                        g=[int(j!=t) for j in range(9)]
                        Z=[0,u*inv(2)%p]+[1 if j==t else Zshared[c[j]]
                                          for j in range(2,8)]+[0]
                        beta=[0 if j==1 else theta if j==t else omega[x]
                              for j,x in enumerate(c)]
                        W=[0 if j==1 else zeta if j==t else kappa*inv(Hp[x])%p
                           for j,x in enumerate(c)]
                        B=[(W[j]+beta[j]*(R-x))%p for j,x in enumerate(c)]
                        betaC=[b*x%p for b,x in zip(beta,c)]
                        A0=[[0]*9 for _ in range(9)]
                        A0[1][0]=A0[1][1]=u*inv(2)%p
                        A0[2][:3]=row2
                        A0[3][1]=Zw
                        for j,z in zip((0,2,3),row3): A0[3][j]=z
                        for j in range(5,8):
                            A0[7][j]=(B[j]-beta[8]*beta[j])*inv(beta[7])%p
                        for i in range(4,8):
                            A0[i][1]=Z[i]
                            for j,f,F in zip((0,2,3,4),Ls,primitives):
                                A0[i][j]=(g[i]*at(F,c[i])+alpha*Z[i]*f[3]
                                          -Z[i]*at(f,u)
                                          -sum(A0[i][k]*g[k]*at(f,c[k])
                                               for k in range(5,i+1)))%p
                        A0[8]=beta
                        ratios=[(Lw[5]-Lw[7]*beta[5]*inv(beta[7]))%p
                                for Lw in (betaC,B)]
                        tails=[(Lw[6]-Lw[7]*beta[6]*inv(beta[7]))%p
                               for Lw in (betaC,B)]
                        M=[]
                        X4=[pow(x,4,p)*e%p for x,e in zip(c,g)]
                        X5=[v*x*inv(5)%p for v,x in zip(X4,c)]
                        for f,target in ((Z,[0]*9),(X4,X5)):
                            rf=[(dot(row,f)-v)%p for row,v in zip(A0,target)]
                            C5,C6=[(f[j]-g[j]*sum(f[k]*at(l,c[j])
                                        for k,l in zip((0,2,3,4),Ls)))%p for j in (5,6)]
                            for i,Lw in enumerate((betaC,B)):
                                M.append([ratios[i]*C5,tails[i]*C5,tails[i]*C6,dot(Lw,rf)])
                        d,_=elim(M)
                        assert d, (h,R,u,v,w,mu,suffix,t)
                        counts[t-5]+=1
                        products[t-5]=products[t-5]*d%p
assert counts==[25200,25200,25200]
assert products==[61584,62998,57580] and prod(products)%p==94795
print("split affine tail counts:", counts, "products:", products, prod(products)%p)


"""Exact split guards for the fully shared stage-ten equal late clocks."""
from itertools import permutations
from math import isqrt

D = [1, -27, 225, -825, 1485, -1287, 429]

def inv(x): return pow(x%p, -1, p)

def hull(xs):
    f=[1]
    for x in xs:
        f=[(-x*(f[j] if j<len(f) else 0)+(f[j-1] if j else 0))%p
           for j in range(len(f)+1)]
    return f

def at(f,x):
    z=0
    for v in reversed(f): z=(z*x+v)%p
    return z

def J(f): return [0]+[v*inv(j+1)%p for j,v in enumerate(f)]
def dot(u,v): return sum(a*b for a,b in zip(u,v))%p

def card(xs):
    ret=[]
    for x in xs:
        f=hull([t for t in xs if t!=x])
        q=inv(at(f,x))
        ret.append([v*q%p for v in f])
    return ret

def elim(M, b=None):
    n=len(M)
    A=[[x%p for x in r]+([] if b is None else [b[i]%p])
       for i,r in enumerate(M)]
    d=1
    for j in range(n):
        i=next((i for i in range(j,n) if A[i][j]),None)
        if i is None: return 0,None
        if i!=j: A[i],A[j],d=A[j],A[i],-d
        t=A[j][j]
        d=d*t%p
        ti=inv(t)
        if b is None:
            for i in range(j+1,n):
                s=A[i][j]*ti%p
                for k in range(j,n):
                    A[i][k]=(A[i][k]-s*A[j][k])%p
        else:
            A[j]=[v*ti%p for v in A[j]]
            for i in range(n):
                if i!=j:
                    s=A[i][j]
                    A[i]=[(v-s*w)%p for v,w in zip(A[i],A[j])]
    return d,None if b is None else [r[-1] for r in A]

def cases(nodes):
    assert all(p%k for k in range(2,isqrt(p)+1))
    assert len(set(nodes)|{0,1})==8
    assert [429*v%p for v in hull(nodes)]==[v%p for v in D]
    for h,R in permutations(nodes,2):
        shared=[1]+[x for x in nodes if x not in (h,R)]
        geom=[0,R]+shared
        Hx={x:hull([y for y in geom if y!=x]) for x in geom}
        Hp={x:at(f,x) for x,f in Hx.items()}
        U={x:at(J(f),R) for x,f in Hx.items()}
        W={x:U[x]*inv(Hp[x])%p for x in geom}
        kappa=W[R]*U[R]%p
        assert kappa and all(W[x] for x in shared)
        MT=list(zip(*[[1,x,U[x],x*U[x],x*x*U[x]] for x in shared]))
        for u,v in permutations(shared,2):
            de,G=elim(MT,[1,u,0,0,0])
            assert de
            G=dict(zip(shared,G))
            alpha=u*(u-v)*(2*u-v)*inv(2)%p
            assert alpha
            Zv=-v**3*inv(6*u*(u-v))%p
            yield R,shared,Hp,W,kappa,u,v,G,alpha,Zv

p=1237
nodes=[184,435,507,731,803,1054]
count=0
product=1
for R,shared,Hp,W,kappa,u,v,G,alpha,Zv in cases(nodes):
    for w in [x for x in shared if x!=v]:
        Zw=w**3*(2*v-w)*inv(6*u*(u-v)*(v-2*w))%p
        guard=(Zw*Hp[v]*G[v]-Zv*Hp[w]*G[w])%p
        assert guard
        product=product*guard%p
        count+=1
assert (count,product)==(2400,201)
print("slot-three active obstruction:",count,product)

p=100279
nodes=[26138,39768,49844,50436,60512,74142]
seed_count=affine_count=0
seed_product=affine_product=1
for R,shared,Hp,W,kappa,u,v,G,alpha,Zv in cases(nodes):
    amplitude=Zv*inv(Hp[v])*inv(G[v])%p
    z_shared={x:Hp[x]*amplitude*G[x]%p for x in shared}
    assert z_shared[v]==Zv
    zstar=-u**3*(2*v-u)*inv(12*alpha)%p
    denominator=(zstar-z_shared[u])%p
    gamma=inv(denominator)
    z_spare=gamma*zstar%p
    w_spare=-kappa*amplitude%p
    seed_count+=1
    seed_product=seed_product*denominator%p

    # Actual scalar input typed by physical seeds, including the spare.
    l2=card([0,u,v])
    row2=[at(J(f),v) for f in l2]
    l3=card([0,v,u])
    row3=[(gamma*at(J(f),u)-z_spare*at(f,u))*inv(g)%p
          for f,g in zip(l3,[1,1,gamma])]
    for order in permutations([x for x in shared if x!=v]):
        if order[0]==u:
            continue  # contradicted by the same spare hull primitive
        c=[0,u,v,u,*order,R]
        g=[1,1,1,gamma,1,1,1,1,1]
        Z=[0,u*inv(2)%p,Zv,z_spare]+[z_shared[x] for x in order]+[0]
        beta=[0 if j in (1,3) else W[x] for j,x in enumerate(c)]
        probe=[0 if j==1 else w_spare if j==3 else
               (kappa*inv(Hp[x])-(gamma*w_spare if x==u else 0))%p
               for j,x in enumerate(c)]
        B=[(probe[j]+beta[j]*(R-c[j]))%p for j in range(9)]
        betaC=[a*x%p for a,x in zip(beta,c)]
        anchors=(0,2,3,4)
        ls=card([c[j] for j in anchors])
        Js=[J(f) for f in ls]
        A=[[0]*9 for _ in range(9)]
        A[1][0]=A[1][1]=u*inv(2)%p
        A[2][:3]=row2
        A[3][1]=z_spare
        for j,x in zip((0,2,3),row3): A[3][j]=x
        # Set the three free coordinates to zero for this base matrix.
        for j in range(5,8):
            A[7][j]=(B[j]-beta[8]*beta[j])*inv(beta[7])%p
        for i in range(4,8):
            A[i][1]=Z[i]
            for j,f,Jf in zip(anchors,ls,Js):
                A[i][j]=(g[i]*at(Jf,c[i])+alpha*Z[i]*f[3]-Z[i]*at(f,u)
                         -sum(A[i][k]*g[k]*at(f,c[k]) for k in range(5,i+1)))\
                              *inv(g[j])%p
        A[8]=beta

        # Independent affine assembly by anchored input residuals.
        C4=[pow(x,4,p)*y%p for x,y in zip(c,g)]
        C5=[z*x*inv(5)%p for z,x in zip(C4,c)]
        probe5=[(L[5]-L[7]*beta[5]*inv(beta[7]))%p for L in (betaC,B)]
        probe6=[(L[6]-L[7]*beta[6]*inv(beta[7]))%p for L in (betaC,B)]
        M=[]
        for f,target in ((Z,[0]*9),(C4,C5)):
            F=[(dot(row,f)-t)%p for row,t in zip(A,target)]
            l5,l6=[(f[j]-g[j]*sum(f[k]*inv(g[k])*at(l,c[j])
                                   for k,l in zip(anchors,ls)))%p for j in (5,6)]
            for m,L in enumerate((betaC,B)):
                M.append([probe5[m]*l5,probe6[m]*l5,probe6[m]*l6,dot(L,F)])
        d,_=elim(M)
        assert d,(R,u,v,order)
        affine_count+=1
        affine_product=affine_product*d%p
assert (seed_count,affine_count)==(600,10800)
assert (seed_product,affine_product)==(22950,50140)
print("seed denominator and affine augmented guards:",[seed_count,affine_count],
      [seed_product,affine_product])
