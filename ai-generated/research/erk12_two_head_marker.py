"""Quadratic terminal marker: shared three-core exact consumer (p=1277).

The tracked proper two-local replay supplies the genuine P0 and B3
coefficient problems. This module adds only their marker restrictions.
"""
from itertools import combinations, permutations
from math import prod
from sympy import Poly, symbols
from sympy.polys.agca.extensions import FiniteExtension, ExtensionElement
from sympy.polys.polyclasses import DMP
X=symbols("X")
p=1277
roots=(340,561,639,717,938)
inv=lambda x:pow(int(x)%p,-1,p)
Z=symbols("Z")
Fcoef=[0,-1,20,-120,300,-330,132]
def marker_banks(mod,shape,a,s,rescues):
    """Verify all twelve projective role tests on every residue factor."""
    base=mod.get_domain()
    assert mod.degree()==3 and shape.degree()<=5 and shape.nth(0)==0
    assert all(mod.eval(y) for y in (1,a,s))
    reflected=Poly(shape.as_expr().subs(X,1-X),X,domain=base)
    assert mod.gcd(reflected).degree()==0
    assert shape.eval(1-a) and shape.eval(1-s)
    mod=mod.monic()
    BZ=Poly(mod.as_expr().subs(X,Z),Z,domain=base)
    BZ=BZ.exquo(BZ.gcd(BZ.diff())).monic()
    Pcoef=[base.convert(shape.nth(i)) for i in range(6)]
    def check(g):
        R=FiniteExtension(g)
        zero,one=R.zero,R.one
        xi=one-R.generator
        def pp(k):
            return ExtensionElement(DMP([k if getattr(k,'ext',None)==base else base.convert(k)],base),R)
        def trim(a):
            while a and not a[-1]:a.pop()
            return a
        def add(a,b):
            c=[zero]*max(len(a),len(b))
            for i,v in enumerate(a):c[i]+=v
            for i,v in enumerate(b):c[i]+=v
            return trim(c)
        def sub(a,b): return add(a,[-v for v in b])
        def mul(a,b):
            if not a or not b:return []
            c=[zero]*(len(a)+len(b)-1)
            for i,u in enumerate(a):
                if not u:continue
                for j,v in enumerate(b):
                    if v:c[i+j]+=u*v
            return trim(c)
        def scale(a,b):
            return [c*b for c in a] if b else []
        def at(a,v):
            x=zero
            for c in a[::-1]:x=x*v+c
            return x
        def divide(a,v):
            q=a[1:]
            for j in range(len(q)-1,0,-1):q[j-1]+=v*q[j]
            if a:assert not (a[0]+v*(q[0] if q else zero))
            return trim(q)
        def rep(x):
            return Poly.new(x.rep,Z)
        def unit(x):
            return g.gcd(rep(x)).degree()==0
        def rem(F,G):
            F=F[:]
            b=G[-1]
            if not unit(b):raise RuntimeError(g.gcd(rep(b)))
            ib=b.inverse()
            while len(F)>=len(G):
                j=len(F)-len(G)
                a=F[-1]*ib
                for k in range(len(G)):F[j+k]-=a*G[k]
                trim(F)
            return F
        def gcd(F,G):
            while G:F,G=G,rem(F,G)
            return F

        pvec=[pp(k) for k in Pcoef]
        fvec=[pp(k) for k in Fcoef]
        A,H=pp(1-a),pp(1-s)
        S=divide(divide(fvec,A),H)[1:]
        U=pvec[1:]
        si,pi=at(S,xi),at(U,xi)
        B=divide(sub(scale(U,si),scale(S,pi)),xi)
        # Ahat(y) = -(y-xi) B(r) - P_e(xi) S_e(r).
        aa=sub(scale(B,xi-A),scale(S,pi))
        ah=sub(scale(B,xi-H),scale(S,pi))
        pa,ph=at(pvec,A),at(pvec,H)
        out=[]
        Rvar=[zero,one]
        for first,second in (([A],[H]),([A],Rvar),([H],Rvar)):
            pair_sum=add(first,second)
            pair_prod=mul(first,second)
            def Gj(z,j):
                z2,z3=mul(z,z),mul(mul(z,z),z)
                if not j:return scale(add(sub(scale(z2,pp(3)),scale(mul(z,pair_sum),pp(4))),
                                          scale(pair_prod,pp(6))),pp(inv(12)))
                return scale(add(sub(scale(z3,pp(12)),scale(mul(z2,pair_sum),pp(15))),
                                 scale(mul(z,pair_prod),pp(20))),pp(inv(60)))
            C=[]
            for j in (0,1):
                GAr,GHr=Gj([A],j),Gj([H],j)
                gau=scale(mul(Rvar,Gj(Rvar,j)),si*(A-H)*pa*ph)
                rau=scale(mul(mul([-H,one],aa),GAr),ph*A*A)
                sau=scale(mul(mul([A,-one],ah),GHr),pa*H*H)
                C.append(divide(divide(add(add(gau,rau),sau),A),H))
            G=gcd(*C)
            finite_deg=len(G)-1
            if finite_deg==0 and not unit(G[0]):raise RuntimeError(g.gcd(rep(G[0])))
            # C has degrees <=3. Projective infinity after clearing uses
            # each actual coefficient's proved degree (3 unless host-host first).
            caps=(2,2) if len(first)==len(second)==1 else (3,3)
            assert all(len(v)<=k+1 for v,k in zip(C,caps))
            inf=g
            for v,k in zip(C,caps):
                if len(v)==k+1:inf=inf.gcd(rep(v[-1]))
            out.append((finite_deg,inf.degree()))

        # Both proper marker roots, but no host is among the first three.
        # Then its three-clock hull is the entire cubic B+pS.
        # The two first-four-word primitives use its quadratic quotient
        # by the third node. All calculations keep the leading value.
        S=S+[zero]*(4-len(S));B=B+[zero]*(4-len(B))
        Qx=[[] for _ in range(3)]
        for i in range(1,4):
            for j in range(i):
                coef=B[i]*S[j]-S[i]*B[j]
                if coef:
                    for t in range(i-j):
                        Qx[i-1-t]=add(Qx[i-1-t],[zero]*(j+t)+[coef])
        def col(n,shift=0):
            return [zero]*shift+n+[zero]*(5-shift-len(n))
        fixed=[col(S),col(S,1),col(B),col(B,1)]
        # Signed 4x4 cofactors of the constant 5x4 physical profile bank.
        cof=[]
        for j in range(5):
            rows=[i for i in range(5) if i!=j]
            q=zero
            for per in permutations(range(4)):
                sign=(-1)**(j+sum(per[i]>per[k] for i in range(4) for k in range(i+1,4)))
                term=one
                for c,l in enumerate(per):
                    term*=fixed[c][rows[l]]
                q=q+term if sign==1 else q-term
            cof.append(q)
        checks=[]
        for j in (0,1):
            chk=[]
            for k in range(3):
                chk=add(chk,scale(Qx[k],cof[k+j+1]*pp(inv(k+j+2))))
            checks.append(chk)
        G=gcd(*checks)
        if len(G)==1 and not unit(G[0]):raise RuntimeError(g.gcd(rep(G[0])))
        inf=g
        for v in checks:
            if len(v)==3:inf=inf.gcd(rep(v[-1]))
        out.append((len(G)-1,inf.degree()))

        # One proper host in the first three, after both proper Q_2 roots
        # were spent. The other omitted nonzero pencil root is r.
        def gcd_poly(F,G):
            d=gcd(F,G)
            if not d:return d
            if not unit(d[-1]):raise RuntimeError(g.gcd(rep(d[-1])))
            return scale(d,d[-1].inverse())
        for h in (A,H):
            Q=Qx
            z_h=add(scale(B,h-xi),scale(S,pi))
            W=[[v] if v else [] for v in z_h]+[[]]*(4-len(z_h))

            wsub=W[1:]
            for k in range(2,0,-1):wsub[k-1]=add(wsub[k-1],scale(wsub[k],h))
            W0=add(W[0],scale(wsub[0],h))
            fixed=[[[v] if v else [] for v in B],Q+[[]],[[v] if v else [] for v in S]]
            lc=[]
            for i in range(4):
                rows=[k for k in range(4) if k!=i]
                aa,bb,cc=([fixed[j][k] for k in rows] for j in range(3))
                z=add(sub(mul(aa[0],sub(mul(bb[1],cc[2]),mul(bb[2],cc[1]))),
                          mul(aa[1],sub(mul(bb[0],cc[2]),mul(bb[2],cc[0])))),
                      mul(aa[2],sub(mul(bb[0],cc[1]),mul(bb[1],cc[0]))))
                lc.append(z if i%2==0 else [-x for x in z])
            def star(v):
                ans=[]
                for c,k in zip(v,lc):ans=add(ans,mul(c,k))
                return ans
            sW=star(wsub)
            def det(G,grade):
                # G means coefficients of its derivative's quadratic
                # input factor. Convert to G_j(X)/X.
                F=[[] for _ in range(5)]
                for j,c in enumerate(G):
                    F[j+grade+1]=scale(c,pp(inv(j+grade+2)))
                fsub=F[1:]
                for k in range(3,0,-1):fsub[k-1]=add(fsub[k-1],scale(fsub[k],h))
                F0=add(F[0],scale(fsub[0],h))
                return sub(mul(W0,star(fsub)),mul(F0,sW))
            # h is the third site; the two first sites are the Q-roots.
            C=[det(Q,j) for j in (0,1)]
            gd=gcd_poly(*C)
            inf=g
            for v in C:
                assert len(v)<=4
                if len(v)==4:inf=inf.gcd(rep(v[-1]))

            if len(gd)==2 and inf.degree()==0 and g.degree()==1:
                # Only residual case in the exact scan: specialize the
                # simple finite r-root. The fourth good read is either r
                # or the other proper host k. G_*=G_1-hG_0 has derivative
                # zero at all three actual preceding clocks.
                r=-gd[0]
                k=H if h==A else A
                qv=[at(coef,r) for coef in Q]
                jv=mul(qv,[-r,one])
                gv=[zero]*5
                for j,c in enumerate(qv):
                    gv[j+2]+=c*pp(inv(j+3))
                    gv[j+1]-=h*c*pp(inv(j+2))
                def cert(Zh,Kh):
                    vv=[col(Zh),col(Zh,1),col(Kh),col(gv)]
                    for rows in combinations(range(5),4):
                        o=zero
                        for perm in permutations(range(4)):
                            v=one
                            for c,j in enumerate(perm):
                                v*=vv[c][rows[j]]
                            if sum(perm[i]>perm[j] for i in range(4) for j in range(i+1,4))%2:
                                v=-v
                            o+=v
                        if o:return o
                    return zero
                p3=mul(qv,[-h,one])
                Ah=(xi-h)*at(B,r)-pi*at(S,r)
                Ak=(xi-k)*at(B,r)-pi*at(S,r)
                assert Ah and Ak and at(S,r), (a,s,xi.as_expr(),r.as_expr())
                K3k=at(p3,k)
                Wk=add(scale(z_h,Ak*K3k),scale(p3,Ah*si*at(U,k)-Ak*at(z_h,k)))
                c0=cert(z_h,mul(jv,[-h,one]))
                c1=cert(Wk,mul(p3,[-k,one]))
                if c0 and c1: gd=[one]
                rescues.append((c0.as_expr(),c1.as_expr()))
            out.append(("third",len(gd)-1,inf.degree()))

            # h is one of the first two. The other first node x is a Q root.
            B0,B1=[det([[],[-h],[one]],j) for j in (0,1)]
            A0,A1=[det([[h],[-one],[]],j) for j in (0,1)]
            E=[sub(mul(A0,B1),mul(B0,A1))]
            for l,k in ((A0,B0),(A1,B1)):
                E.append(add(sub(mul(Q[2],mul(k,k)),mul(Q[1],mul(l,k))),
                             mul(Q[0],mul(l,l))))
            gd=gcd_poly(gcd_poly(E[0],E[1]),E[2])
            inf=g
            for v,k in zip(E,(2,4,4)):
                assert len(v)<=k+1
                if len(v)==k+1:inf=inf.gcd(rep(v[-1]))
            out.append(("one-first",len(gd)-1,inf.degree()))


        def colp(v,d):
            return v+[[] for k in range(d-len(v))]
        def const(v):return [v] if v else []
        def cofactors(columns,d):
            res=[]
            for i in range(d):
                rr=[j for j in range(d) if j!=i]
                answer=[]
                for pm in permutations(range(d-1)):
                    t=[one]
                    for k,idx in enumerate(pm):
                        t=mul(t,columns[k][rr[idx]])
                        if not t:break
                    if (i+sum(pm[j]>pm[k] for j in range(d-1) for k in range(j+1,d-1)))%2:
                        answer=sub(answer,t)
                    else:answer=add(answer,t)
                res.append(answer)
            return res
        # Any {0,h} marker with no host in the first three.
        # The omitted fourth offhost pencil root is r; K_r is cubic.
        for h in (A,H):
            S0=divide(divide(fvec,zero),h)
            cs,cp=at(S0,xi),at(pvec,xi)
            B0=divide(sub(scale(pvec,cs),scale(S0,cp)),xi)
            B0=B0+[zero]*(5-len(B0))
            Q=[[] for i in range(4)]
            for i in range(1,5):
                for j in range(i):
                    co=B0[i]*S0[j]-S0[i]*B0[j]
                    if co:
                        for k in range(i-j):
                            Q[i-1-k]=add(Q[i-1-k],[zero]*(j+k)+[co])
            bank=[colp([[]]*shift+[const(z) for z in vv],6)
                       for vv,shift in ((S0,0),(S0,1),(B0,0),(B0,1))]
            bank.append(colp(Q,6))
            cof=cofactors(bank,6)
            L=[ [scale(cof[i+j+2],pp(inv(i+j+2))) for i in range(3)] for j in (0,1)]
            p2=[sub(mul(L[0][i],L[1][j]),mul(L[1][i],L[0][j]))
                     for i,j in ((1,2),(2,0),(0,1))]
            # Then K_r belongs to span of this quadratic and its X-shift.
            Q2=colp(p2,4)
            XQ2=[[]]+p2
            C=[]
            for i,j,k in combinations(range(4),3):
                u,v,w=[(Q2[x],XQ2[x],Q[x]) for x in (i,j,k)]
                C.append(add(sub(mul(u[0],sub(mul(v[1],w[2]),mul(v[2],w[1]))),
                                 mul(u[1],sub(mul(v[0],w[2]),mul(v[2],w[0])))),
                             mul(u[2],sub(mul(v[0],w[1]),mul(v[1],w[0])))))
            gd=[]
            for cc in C:gd=gcd_poly(gd,cc)
            inf=g
            for cc in C:
                assert len(cc)<=8
                if len(cc)==8:inf=inf.gcd(rep(cc[-1]))
            out.append(("quartic-no-host",len(gd)-1,inf.degree()))

        # Q_2={0,h}, exactly one host among the first three. The symmetric
        # offhost pair is quadratic Q=X²+q₁X+q₀, with projective coefficients.
        # Rank is on homogeneous quadrics, including any reduction at q₂=0.
        import numpy as np
        p0=p
        bd=base.rank if hasattr(base,"rank") else 1
        gd0=g.degree()
        size=bd*gd0
        assert p0**3 * size**2 < 2**63
        def tomod(u):
            return int(u)%p0
        def vec(u):
            if not u:return np.zeros(size,dtype=np.int64)
            v=np.zeros(size,dtype=np.int64)
            for i,c in enumerate(reversed(u.rep.to_list())):
                if hasattr(c,"rep"):
                    for j,t in enumerate(reversed(c.rep.to_list())):
                        v[i*bd+j]=tomod(t)
                else:v[i*bd]=tomod(c)
            return v
        bbase=[base.one] if not hasattr(base,"basis") else base.basis
        basis=[w*ExtensionElement(DMP([u],base),R) for w in R.basis for u in bbase]
        unit_vec=vec(one)
        mt=np.stack([vec(v*w) for v in basis for w in basis]).reshape(size,size,size)
        def vec_unitsolve(v):
            if size==1:return np.array([inv(v[0])],dtype=np.int64)
            # Columns of multiplication by v; add the literal unit target.
            m=np.concatenate((np.einsum("i,ijk->kj",v,mt)%p0,unit_vec[:,None]),axis=1)
            for j in range(size):
                ks=np.flatnonzero(m[j:,j])
                if not ks.size:
                    y=zero
                    for k,t in enumerate(v):
                        if t:y+=basis[k]*pp(int(t))
                    raise RuntimeError(g.gcd(rep(y)))
                k=j+ks[0]; m[[j,k]]=m[[k,j]]
                m[j]=(m[j]*inv(m[j,j]))%p0
                sco=m[:,j].copy(); sco[j]=0
                m=(m-sco[:,None]*m[j,:])%p0
            return m[:,-1]
        def mfield(x,y):
            return np.einsum("...i,...j,ijk->...k",x,y,mt,optimize=False)%p0
        def rank(A):
            n,d,sd=A.shape
            pv=0
            for j in range(d):
                ix=np.nonzero(np.any(A[pv:,j,:],axis=1))[0]
                if not ix.size:continue
                i=pv+ix[0]; A[[pv,i]]=A[[i,pv]]
                u=vec_unitsolve(A[pv,j,:])
                assert np.array_equal(mfield(A[pv,j,:],u),unit_vec)
                A[pv,j:,:]=mfield(A[pv,j:,:],u)
                if pv+1<n:
                    r=mfield(A[pv+1:,j:j+1,:],A[pv,j:,:])
                    A[pv+1:,j:,:]=(A[pv+1:,j:,:]-r)%p0
                pv+=1
                if pv==n:break
            return pv
        def mac(polys,ds,d):
            rows=[]
            mon=lambda t:[(i,j) for i in range(t+1) for j in range(t+1-i)]
            cols=mon(d);idx={k:i for i,k in enumerate(cols)}
            for q,e in zip(polys,ds):
                assert all(i+j<=e for i,j in q)
                v={ij:vec(x) for ij,x in q.items()}
                for i,j in mon(d-e):
                    row=np.zeros((len(cols),size),dtype=np.int64)
                    for (a0,b0),x in v.items():row[idx[i+a0,j+b0]]=x
                    rows.append(row)
            return len(cols)-rank(np.stack(rows))
        def bc(u):return {(0,0):u} if u else {}
        def bscale(f,u):return {k:x*u for k,x in f.items()} if u else {}
        def badd(F,G):
            v=F.copy()
            for k,y in G.items():
                x=v.get(k,zero)+y
                if x:v[k]=x
                elif k in v:del v[k]
            return v
        def bsub(F,G):
            return badd(F,{k:-x for k,x in G.items()})
        def bmul(F,G):
            v={}
            for (i,j),x in F.items():
                for (k,l),y in G.items():
                    w=i+k,j+l
                    t=v.get(w,zero)+x*y
                    if t:v[w]=t
                    elif w in v:del v[w]
            return v
        def bmatcof(columns,d):
            result=[]
            for i in range(d):
                rr=[j for j in range(d) if j!=i]
                t={}
                for pm in permutations(range(d-1)):
                    v=bc(one)
                    for k,idx in enumerate(pm):
                        v=bmul(v,columns[k][rr[idx]])
                        if not v:break
                    if (i+sum(pm[j]>pm[k] for j in range(d-1) for k in range(j+1,d-1)))%2:
                        t=bsub(t,v)
                    else:t=badd(t,v)
                result.append(t)
            return result
        def bstar(F,G):
            ans={}
            for x,y in zip(F,G):ans=badd(ans,bmul(x,y))
            return ans
        b1={(1,0):one};b0={(0,1):one}
        Q=[b0,b1,bc(one)]
        for h in (A,H):
            S0=divide(divide(fvec,zero),h)
            cs,cp=at(S0,xi),at(pvec,xi)
            B0=divide(sub(scale(pvec,cs),scale(S0,cp)),xi)
            B0=B0+[zero]*(5-len(B0))
            Z0=add(scale(B0,h-xi),scale(S0,cp))
            constcol=lambda f:[bc(z) for z in f]
            cscol=constcol(S0)
            q0=Q+[{},{}]; q1=[{},*Q,{}]; q2=[{},{},*Q]
            cof=bmatcof([cscol,q0,q1,q2],5)
            C=bstar(cof,constcol(B0))
            # Division by X-h is synthetic after subtracting the endpoint.
            def h_div(F):
                F=F+[{}]*(6-len(F))
                v=F[1:]
                for k in range(4,0,-1):v[k-1]=badd(v[k-1],bscale(v[k],h))
                return badd(F[0],bscale(v[0],h)),v
            hv,hd=h_div(constcol(Z0))
            zh_at=at(Z0,h)
            d0=bstar(cof,hd)
            assert hv==bc(zh_at)
            def prim(q,j):
                return [{}]*(j+2)+[bscale(f,pp(inv(i+j+2))) for i,f in enumerate(q)]
            def check(F):
                fv,fd=h_div(F)
                return bsub(bscale(bstar(cof,fd),zh_at),bmul(fv,d0))
            K=[check(prim(Q,j)) for j in (0,1)]
            res0=mac([C,*K],[3,4,4],6)
            L=[check(prim([bc(h),bc(-one),{}],j)) for j in (0,1)]
            N=[check(prim([{},bc(-h),bc(one)],j)) for j in (0,1)]
            E=[bsub(bmul(L[0],N[1]),bmul(L[1],N[0]))]
            E.extend(badd(bsub(bmul(y,y),bmul(b1,bmul(x,y))),bmul(b0,bmul(x,x)))
                        for x,y in zip(L,N))
            res1=mac([C,*E],[3,6,7,7],8)
            out.append(("quartic-one-host",res0-6,res1-12))
        return out
    def rec(g):
        try:return [(g.degree(),check(g))]
        except RuntimeError as err:
            q=err.args[0].monic()
            if not 0<q.degree()<g.degree():return [(g.degree(),[("nonunit",q.degree())])]
            return rec(q)+rec(g.exquo(q).monic())
    return rec(BZ)

def marker_zero(P0):
    K=P0.get_domain()
    conv=lambda x:K.convert(int(x)%p)
    zs=[1-y for y in roots]
    out=[]
    for a,b,c in permutations(zs,3):
        row=[[],[]]
        ns=(a,b,c)
        for j in range(2):
            E=K.zero;F=K.zero
            for x in ns:
                Gj=(x**(4+j)*inv(4+j)-(a+b)*x**(3+j)*inv(3+j)
                    +a*b*x**(2+j)*inv(2+j))%p
                w=conv(Gj*inv(prod(x-y for y in ns if y!=x)))*prod(
                    (K.convert(P0.eval(y)) for y in ns if y!=x), start=K.one)
                E+=w
                F+=w*conv(x)
            row[j]=(E,F)
        m=row[0][0]*row[1][1]-row[1][0]*row[0][1]
        out.append(m)
    return out



class MarkerAudit:
    """Collect the existing weighted frames; every role is still checked."""

    def __init__(self):
        self.counts={"final":0,"repeat":0,"one-mark":0}
        self.products={tag:1 for tag in self.counts}
        self.rescues=[]
        self.cache={}

    def __call__(self,tag,B3,P0,a,s,factor=None):
        assert (factor is not None)==(tag=="one-mark")
        if tag=="final":
            outcome=marker_banks(B3,P0,a,s,self.rescues)
        else:
            key=(B3,P0,a,s)
            if key not in self.cache:
                self.cache[key]=marker_banks(B3,P0,a,s,self.rescues)
            outcome=self.cache[key]
        assert outcome and all(len(tests)==12 and all(v[-2:]==(0,0) for v in tests)
                               for _,tests in outcome), (tag,a,s,outcome)
        z=marker_zero(P0)
        assert len(z)==60 and all(z)
        if factor is None:
            value=prod(int(v.as_expr()) if hasattr(v,'as_expr') else int(v) for v in z)
        else:
            K=P0.get_domain()
            value=factor.monic().resultant(Poly(prod(z,start=K.one).as_expr(),
                                                 factor.gen,modulus=p))
        self.counts[tag]+=1
        self.products[tag]=self.products[tag]*int(value)%p

    def finish(self):
        assert tuple(self.counts.values())==(120,120,162)
        assert tuple(self.products.values())==(891,664,143)
        assert len(self.cache)==101
        assert self.rescues==[(-241,253),(474,60),(-167,-107),(-504,-386),
                              (-14,-558),(-290,-394)]
        print("two-head terminal marker p1277: final 120/891; repeated 120/664 + 162/143")
        print("all twelve nonzero-marker cuts passed per fibre; fourth minors:",
              self.rescues)
