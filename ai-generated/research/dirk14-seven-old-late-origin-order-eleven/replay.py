from geometry import S, Fraction, balanced, o
from sympy.polys.rings import ring

def plus(a,b,c):return [u+c*v for u,v in zip(a,b)]

class Pencil:
    def __init__(self,T):
        G=self.G=T.G;self.T=T
        E,r,u,ker=T.shape
        hs=[v for v in T.im]
        inds=[]
        for i,v in enumerate(hs):
            if o.rank([hs[i0]for i0 in inds]+[v])>len(inds):inds.append(i)
        assert len(inds)==2
        pp=[hs[i]for i in inds]
        jj=[]
        for j in range(10,1,-1):
            k=[h[j]/T.w[j]for h in pp]
            if o.rank([c for i,c in jj]+[k])>len(jj):jj.append((j,k))
        assert len(jj)==2
        coef=[v for j,v in jj]
        print("Independent h/raw scalar weight at original late columns",[j for j,_ in jj],flush=True)

        bas=[ker[i]for i in inds]
        v=[]
        for j in range(2):
            s=o.solve(coef,[G.O if i==j else G.Z for i in range(2)])
            v.append([s[0]*u+s[1]*w for u,w in zip(*bas)])
        qs0=[T.h[j]/T.w[j]for j,_ in jj]
        print("Reference raw h ratios",*[G.K.to_sympy(z).evalf(7)for z in qs0],flush=True)
        z0=plus(plus(u,v[0],-qs0[0]),v[1],-qs0[1])
        self.center=z0
        self.v=v
        n0=T.add(T.N0,z0)
        self.n0=n0
        hn=T.atr(n0,T.d)
        ns=[]
        hh=[]
        for p in v:
            n1=T.add(T.N0,p)
            n1=[[a-b for a,b in zip(x,y)]for x,y in zip(n1,T.N0)]
            ns.append(n1)
            hh.append([G.dot(g,p)for g in T.hlin])
        sol=G.affine(E+T.hlin,[G.Z]*(len(E)+13))
        assert sol[2] is not None
        self.fixed=sol[3]
        print("Fixed full h field rank",sol[0],"remaining dimension",len(self.fixed),flush=True)
        assert sol[0]==39 and len(self.fixed)==6
        self.hn=hn
        self.hh=hh
        self.ns=ns

    def equations(self):
        G=self.G;T=self.T
        RP,s,t=ring("s,t",G.K)
        self.RP=RP
        self.ss,self.tt=s,t
        u=[RP.one,s,t]
        H=[self.hn,*self.hh]
        N=[self.n0,*self.ns]
        eq=[];rhs=[]
        for z in T.rep[0]:
            m=[T.duald(z,d)for d in H]
            eq.append([sum((u[j]*G.dot(f,p)for j,f in enumerate(m)),RP.zero)for p in self.fixed])
            V=[T.act(n,z)for n in N]
            val=sum((u[j]*u[k]*G.dot(d,v)for j,d in enumerate(H)for k,v in enumerate(V)),RP.zero)
            rhs.append(-val)
        self.eq,self.rhs=eq,rhs

    def project(self):
        G=self.G;T=self.T;RP=self.RP
        equ=self.eq;rhs=self.rhs
        zero=G.Z
        def at0(p):return p.get((0,0),zero)
        cs=[]
        cols=[[at0(r[j])for r in equ]for j in range(len(equ[0]))]
        for j,c in enumerate(cols):
            if o.rank([cols[k]for k in cs]+[c])>len(cs):cs.append(j)
        rs=[]
        mat=[[cols[j][k]for j in cs]for k in range(len(equ))]
        for j,r in enumerate(mat):
            if o.rank([mat[k]for k in rs]+[r])>len(rs):rs.append(j)
        assert len(cs)==len(rs)==2
        omit=sorted(set(range(len(equ)))-set(rs))
        hold=sorted(set(range(len(equ[0])))-set(cs))
        def det(a):
            if len(a)==2:return a[0][0]*a[1][1]-a[0][1]*a[1][0]
            return sum(((-1)**i*a[0][i]*det([[x for j,x in enumerate(r)if i!=j]for r in a[1:]])for i in range(len(a))),RP.zero)
        base=det([[equ[i][j]for j in cs]for i in rs])
        assert base and at0(base)
        assert all(not det([[equ[i][j]for j in cs+[a]]for i in rs+[b]])for a in hold for b in omit)
        out=[det([[equ[i][j]for j in cs]+[rhs[i]]for i in rs+[b]])for b in omit]
        common=out[0].gcd(out[1])
        print("Exact pivot / compatibility degrees",max(map(sum,base)),[max(map(sum,a))for a in out],
              "common",max(map(sum,common)),"shared by pivot",max(map(sum,common.gcd(base))),flush=True)
        self.base,self.out,self.common=base,out,common
        assert max(map(sum,base))==2 and all(max(map(sum,a))==3 for a in out)
        assert max(map(sum,common))==2 and max(map(sum,common.gcd(base)))==2
        return out

    def specialize(self,s,t):
        T=self.T; G=self.G
        N=T.add(self.n0,plus([s*w for w in self.v[0]],self.v[1],t))
        h=T.atr(N,T.d)
        ell=[T.duald(z,h)for z in T.rep[0]]
        E,r,*_=T.shape
        A=E+T.hlin+ell
        rhs=[G.Z]*(len(E)+13)+[-G.dot(h,T.act(N,z))for z in T.rep[0]]
        sol=G.affine(A,rhs,False)
        print("Rechecked undivided ranks",sol[:2],flush=True)
        assert sol[:2]==(41,41) and sol[2] is not None
        return T.add(N,sol[2])

def intersection(P):
    G=P.G
    h=[u.exquo(P.common)for u in P.out]
    assert all(max(map(sum,x))==1 for x in h)
    A=[[p.get(m,G.Z)for m in [(1,0),(0,1)]]for p in h]
    B=[-p.get((0,0),G.Z)for p in h]
    assert o.rank(A)==2
    s,t=o.solve(A,B)
    print("Exact affine intersection displays",*[G.K.to_sympy(v).evalf(15)for v in (s,t)],flush=True)
    vals=lambda p:sum((a*s**i*t**j for (i,j),a in p.items()),G.Z)
    assert vals(P.base) and all(not vals(p)for p in P.out)
    print("Selected pivot live?",bool(vals(P.base)),flush=True)
    N=P.specialize(s,t)
    return N

def literal(T,N):
    G=T.G
    K = S.QQ.algebraic_field(S.sqrt(15),*G.radicals)
    F=K.from_sympy(G.K.ext.as_expr())
    r=[F**i for i in range(G.Kdeg)]
    old=(o.K,o.Z,o.O,o.R,o.X)
    R,X=ring('X',K)
    o.K,o.Z,o.O,o.R,o.X=K,K.zero,K.one,R,X
    Z,O=o.Z,o.O
    normal=lambda v:sum((K.from_sympy(S.Rational(str(c)))*u for c,u in zip(list(v.to_list())[::-1],r)),Z)
    if len(G.radicals)==0:raise RuntimeError
    try:
        co,ho,Ao,D=o.named()
        sig0 = [o.dot(w,[x**4 for x in co])-z**5/5 for w,z in zip(Ao,co)]
        sig1 = [o.dot(w,[x*y for x,y in zip(co,ho)])for w in Ao]
        sig=[X**5-D([z**5 for z in co]),D(sig0),D(sig1)]
        sSh=[R.from_dict({m:normal(v)for m,v in p.items()})for p in G.Sig]
        assert o.rank([[p.get((j,),Z)for j in range(6)]for p in sig+sSh])==3
        assert all(o.val(p,Z)==o.val(p,O)==o.J(p,O)==Z for p in sig)
        N=[[normal(x)for x in a]for a in N]
        bend=list(map(normal,T.w));b=list(map(normal,T.bold))+bend
        cl=list(map(normal,T.cl));c=co+cl
        assert c[0]==c[-1]==Z and b[7]==b[8]==Z and len(set(c[7:]))==13
        assert len([x for x in b if x])==13 and N[-1][-1]==O and any(N[-1][2:-1])
        assert all(t!=h for i,t in enumerate(cl)for k,h in enumerate(co) if i<len(cl)-1 or k!=0)
        dec=[D([O if j==i else Z for j in range(7)])for i in range(7)]
        vdec=[[o.val(p,x)for x in cl]for p in dec]
        A=Ao+[[o.J(p,x)-o.dot(row,u)for p,u in zip(dec,vdec)]+row for x,row in zip(cl,N)]
        assert len(A)==20 and all(len(row)==i+1 for i,row in enumerate(A))
        assert [sum(row,Z)for row in A]==c
        assert all(o.dot(b,[o.power(x,j)for x in c])==O/(j+1)for j in range(14))
        assert all(sum((b[i]*A[i][j]for i in range(j,20)),Z)==b[j]*(O-c[j])for j in range(20))

        coords=[O-x for x in cl]
        def adj(z):
            return [sum((z[i]*N[i][k]for i in range(k,len(N))),Z)for k in range(len(N))]
        def df(j):
            return [a-w*x**(j+1)/(j+1)for a,w,x in zip(adj([w*o.power(x,j)for w,x in zip(bend,coords)]),bend,coords)]
        defs=[df(j)for j in range(7)]
        assert not any(defs[0]) and defs[1][:-1]==[Z]*12 and defs[1][-1]
        d=defs[1]
        h=adj(d)
        assert h[:2]==[Z]*2 and not any(o.dot(adj(h),[o.val(f,x)for x in cl])for f in [X*(X-1)*X**i for i in range(5)])
        assert defs[2]==[normal(T.lam)*a+normal(T.eta)*dj for a,dj in zip(h,d)]
        P=[X*(X-1)*X**i for i in range(6)]
        assert all(not o.dot(h,[o.val(f,x)for x in cl])for f in P)
        # The full 20-column readout equals the raw residual readout, not
        # a conjugate using zero helper weights.
        coord=[O-x for x in c]
        for j,dj in enumerate(defs):
            full=[sum((b[i]*o.power(coord[i],j)*A[i][k] for i in range(k,20)),Z)
                  -b[k]*coord[k]**(j+1)/(j+1) for k in range(20)]
            assert full==[-o.dot(dj,u) for u in vdec]+dj
        print("Literal fields, row sums, signed P13, raw D0, local D1, and paid D2 coupling replayed.",flush=True)
        trees,sz=o.trees(12)
        v={():[O]*20}
        f={():Fraction(1)}
        sh={k:[]for k in (7,8,9)}
        fail=None
        for k in range(1,13):
            for t in trees[k]:
                if t:
                    v0=[O]*20
                    f0=Fraction(1)
                    for u in t:
                        prev=v[u]
                        v0=[a*o.dot(row,prev)for a,row in zip(v0,A)]
                        f0*=f[u]/sz[u]
                    v[t],f[t]=v0,f0
                z=v[t];n=K.convert(f[t])
                if k<=11:
                    assert o.dot(b,z)==n/k,(k,t)
                if k<=9:
                    decoder=D(z[:7])
                    r=[a-o.val(decoder,x)for x,a in zip(cl,z[7:])]
                    assert not o.dot(d,r)
                    if k<=8:assert not o.dot(defs[2],r) and not o.dot(h,r)
                    if k<=7:
                        assert all(not o.dot(t,r)for t in defs)
                        if k<7:assert all(a==n*o.power(x,k-1)for x,a in zip(cl,z[7:]))
                        else:assert all(z[j]==n*o.power(c[j],6)for j in range(20)if b[j])
                    for U in sh:
                        if k<=U and all(sz[u]<=6 for u in t):sh[U].append(r)
                if k==12 and o.dot(b,z)!=n/k:
                    fail=t
                    break
            print("Original rooted check through size",k,"unfiltered count",len(trees[k])if k<=11 else None,flush=True)
        assert [o.rank(sh[i])for i in (7,8,9)]==[7,8,9]
        assert fail==((),(),(),((),)*7)
        size_twelve=96*o.dot(b,[x**3*o.dot(row,[y**7 for y in c])for x,row in zip(c,A)])-O
        assert size_twelve
        print("Strict original ordinary order-twelve failure tree",fail,flush=True)
        print("Total original rooted conditions through eleven",sum(map(len,trees[1:12])),flush=True)
        assert sum(map(len,trees[1:12]))==3047
        paid=0
        for t in trees[7]:
            g=[o.dot(row,v[t]) for row in A]
            h=K.convert(f[t])
            for p in range(7):
                assert o.dot(b,[u*o.power(x,p) for x,u in zip(c,g)])==h/(7*(8+p))
                paid+=1
        assert paid==336
        print("Exact original mixed reads for the max-child-seven family through fourteen:",paid,flush=True)
    finally:
        o.K,o.Z,o.O,o.R,o.X=old

def full_replay():
    T=balanced()
    P=Pencil(T)
    P.equations()
    P.project()
    N=intersection(P)
    assert N, "Unique regular residual intersection failed actual undivided rank."
    literal(T,N)
    return T,N

if __name__=="__main__":
    full_replay()
