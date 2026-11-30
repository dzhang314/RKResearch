"""Fix one raw adjoint vector, then pay its actual next-grade tests linearly."""
import importlib.util
from pathlib import Path

from flint import fmpq,fmpq_mat

HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location(
    "nine",HERE.parent/"dirk14-seven-old-two-zero-helpers-depth-one/replay.py")
nine=importlib.util.module_from_spec(spec)
spec.loader.exec_module(nine)

o=nine.o
K,X,R,Z,O=nine.K,nine.X,nine.R,nine.Z,nine.O
val,J,dot,solve,rank=nine.val,nine.J,nine.dot,nine.solve,nine.rank


def sol(E,b,label,with_kernel=False):
    mat=nine.bigmat(E,b)
    rref,full=mat.rref()
    n=mat.ncols()-1
    coeff=fmpq_mat([[mat[i,j] for j in range(n)]for i in range(mat.nrows())]).rank()
    print(label,": coefficient / augmented rational ranks",coeff,full,flush=True)
    if coeff!=full:return None
    ar=[fmpq(0)]*n
    piv=[]
    for i in range(full):
        j=next(j for j in range(n)if rref[i,j])
        ar[j]=rref[i,n]
        piv.append(j)
    center=nine.reconstruct(ar,n//2)
    if not with_kernel:return center
    kernel=[]
    for col in (j for j in range(n)if j not in piv):
        ar=[fmpq(0)]*n
        ar[col]=fmpq(1)
        for i,j in enumerate(piv):
            ar[j]=-rref[i,col]
        kernel.append(nine.reconstruct(ar,n//2))
    return center,kernel


def build():
    A,b,c=nine.linear()
    co,ho,Ao,D=o.named()
    cl=c[7:];w=b[7:];xx=[O-z for z in cl]
    Nr=[r[7:]for r in A[7:]]
    Q0=[dot(r,[z**4 for z in co])-y**5/5 for r,y in zip(Ao,co)]
    S0=[dot(r,[z*h for z,h in zip(co,ho)])for r in Ao]
    sig=[X**5-D([z**5 for z in co]),D(Q0),D(S0)]
    Q=[[val(p,x)for x in cl[:3]]for p in sig]
    dec=[D([O if j==i else Z for j in range(7)])for i in range(7)]

    def assemble(N):
        return Ao+[[J(p,x)-dot(r,[val(p,y)for y in cl])for p in dec]+r
                   for x,r in zip(cl,N)]
    def residue(v):
        H=D(v[:7])
        return [h-val(H,x)for x,h in zip(cl,v[7:])]
    def defect(N,k):
        return [sum((w[i]*nine.powers(xx[i],k)*N[i][j]for i in range(j,13)),Z)-
                w[j]*xx[j]**(k+1)/(k+1)for j in range(13)]
    bm=[]
    for j in range(3,13):
        rr=solve(Q,[-val(p,cl[j])for p in sig])
        bm.append(rr+[O if j==k else Z for k in range(3,13)])
    ix=[(i,j)for j in range(3,13)for i in range(j+1,13)]
    assert len(ix)==45
    def add(N,coeff):
        N=[q+[Z]*(13-len(q))for q in N]
        for (i,j),z in zip(ix,coeff):
            for k,s in enumerate(bm[j-3]):
                N[i][k]+=z*s/w[i]
                N[j][k]-=z*s/w[j]
        return [r[:j+1]for j,r in enumerate(N)]
    def dual(z,k):
        return [(xx[i]**k-xx[j]**k)*dot(bm[j-3],z)for i,j in ix]

    st={t:(i,residue(v))for i,t,v,f in nine.stages(A,8)}
    Z7=nine.independent([z for i,z in st.values()if i<=7])
    Z8s=nine.independent([z for t,(i,z)in st.items()if i<=7 or len(t)!=1])
    print("Actual ranks Z7 and the cumulative shallow Z8",len(Z7),len(Z8s),flush=True)
    E=[dual(z,i)for i in range(1,7)for z in Z7]
    zero=[Z]*len(E)
    E1=[dual(z,1)for z in Z8s]
    D1=defect(Nr,1)
    first_kernel=sol(E+E1,zero+[-dot(D1,z)for z in Z8s],"Shallow grade-eight placement",True)
    if first_kernel is None:return
    first,kernel=first_kernel
    Eq=[[(xx[i]-xx[j])*bm[j-3][k]for i,j in ix]for k in range(13)]
    E=E+Eq
    zero=[Z]*len(E)
    dirs=[];dd=[]
    for f in kernel:
        im=[dot(q0,f)for q0 in Eq]
        if rank([*dd,im])>len(dd):
            dirs.append(f)
            dd.append(im)
    print("Exact remaining D1 image dimension",len(dirs),flush=True)
    from functools import reduce
    from itertools import permutations
    from operator import mul
    from sympy.polys.rings import ring
    RP,T=ring("t",K)

    def pol(a):
        return RP.from_dict({(j,):v for j,v in enumerate(a)})

    def det(cols):
        n=len(cols)
        p=RP.zero
        for ip in permutations(range(n)):
            s=(-1)**sum(ip[i]>ip[j]for i in range(n)for j in range(i+1,n))
            p+=s*reduce(mul,[cols[j][ip[j]]for j in range(n)],RP.one)
        return p

    _,kernel2=sol(E,zero,"Fixed full D1 homogeneous rank",True)
    Y=[]
    basev=[[val(p,x)for x in cl]for p in sig]
    for z in Z7:
        if rank(basev+[z])>len(basev):
            basev.append(z)
            Y.append(z)
    assert len(Y)==4
    N0=add(Nr,first)
    d0=defect(N0,1)
    assert d0[:2]==[Z,Z]
    B=X*(X-1)
    assert all(not dot(d0,[val(B*(X**i),x)for x in cl])for i in range(6))

    def act(z,d,k):
        return dot(k,[(d[i]/w[i]-d[j]/w[j])*dot(bm[j-3],z)for i,j in ix])

    cols0=[[act(z,d0,k)for z in Y]for k in kernel2]
    inds=[]
    for i,c0 in enumerate(cols0):
        if rank([cols0[j]for j in inds]+[c0])>len(inds):inds.append(i)
    assert len(inds)==3
    print("Fixed-adjoint unary rank at center =",len(inds),flush=True)
    for j,(var,d1) in enumerate(zip(dirs,dd)):
        N1=add(Nr,var)
        N1=[[a-b for a,b in zip(u,v)]for u,v in zip(N1,Nr)]
        assert d1[:2]==[Z,Z]
        acts=[[pol([c0,act(z,d1,k)])for z,c0 in zip(Y,r)]for r,k in zip(cols0,kernel2)]
        C=[acts[i]for i in inds]
        assert all(not det(C+[a])for a in acts)
        rhs=[]
        for z in Y:
            a,b0=[dot(r,z)for r in N0],[dot(r,z)for r in N1]
            rhs.append(pol([-dot(d0,a),-dot(d1,a)-dot(d0,b0),-dot(d1,b0)]))
        f=det(C+[rhs])
        print("Line",j,"polynomial degree",f.degree(),flush=True)
        expr=f.as_expr()
        lead=K.to_sympy(f.LC)
        FF=o.S.Poly(expr/lead,domain=K)
        factors=o.S.factor_list(FF)[1]
        print("Exact factor degrees",[(t.degree(),m)for t,m in factors],flush=True)
        for factor,m in factors:
            if factor.degree()!=1:continue
            v=K.convert(-factor.nth(0)/factor.nth(1))
            en=[a+v*b for a,b in zip(first,var)]
            Np=add(Nr,en)
            d=[a+v*b for a,b in zip(d0,d1)]
            assert d==defect(Np,1)
            eq=[[(d[i]/w[i]-d[l]/w[l])*dot(bm[l-3],z)for i,l in ix]for z in Y]
            rr=[-dot(d,[dot(n,z)for n in Np])for z in Y]
            addn=sol(E+eq,zero+rr,"Exact selected-line compatibility")
            if addn is None:continue
            N=add(Np,addn)
            assert defect(N,1)==d and not any(defect(N,0))
            assert all(not dot(defect(N,k),z)for k in range(1,7)for z in Z7)
            assert all(dot(n,[val(p,x)for x in cl])==(J(p,cl[i])if i>=2 else Z)
                       for i,n in enumerate(N)for p in sig)
            print("Selected exact linear factor on line",j,
                  "; decimal display",K.to_sympy(v).evalf(12),flush=True)
            A1=assemble(N)
            lost={}
            for i,t,z,f in nine.stages(A1,11):
                if i<=8:assert not dot(d,residue(z))
                if dot(b,z)!=f/i:lost[i]=lost.get(i,0)+1
            print("Actual rooted failures through eleven",lost,flush=True)
            assert lost=={11:917}
            return A1,b,c
    raise AssertionError("No admissible exact linear factor on the certified pencil lines")


if __name__=="__main__":
    build()
