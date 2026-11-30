"""Exact raw high output-moment linear solve after the two helper repairs."""
from fractions import Fraction
import importlib.util
from pathlib import Path

from flint import fmpq,fmpq_mat

HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location(
    "init",HERE.parent/"dirk14-seven-old-two-zero-mass-first-helpers/replay.py")
init=importlib.util.module_from_spec(spec)
spec.loader.exec_module(init)
o=init.old
K,X,R,Z,O=init.K,init.X,init.R,init.Z,init.O
val,J,q,dot,solve,rank=o.val,o.J,o.q,o.dot,o.solve,o.rank
rt=K.from_sympy(o.S.sqrt(15))


def powers(x,k):return x**k if k else O


def stages(A,limit):
    orders,sz=o.trees(limit)
    ff={():Fraction(1)}
    v={():[O]*len(A)}
    for i in range(1,limit+1):
        for t in orders[i]:
            if t:
                vv=[O]*len(A); f=Fraction(1)
                for u in t:
                    vv=[x*dot(r,v[u])for x,r in zip(vv,A)]
                    f*=ff[u]/sz[u]
                v[t],ff[t]=vv,f
            yield i,t,v[t],K.convert(ff[t])


def independent(rows):
    b=[]
    for r in rows:
        if rank([*b,r])>len(b):b.append(r)
    return b


def rational_pair(a):
    v=list(a.to_list())
    assert len(v)<=2
    lo,hi=([0]*(2-len(v))+v)[::-1]
    return fmpq(str(lo)),fmpq(str(hi))


def bigmat(eqs,rhs):
    out=[]
    for r,z in zip(eqs,rhs):
        p=[rational_pair(x)for x in r]
        a,b=rational_pair(z)
        out.append([v for i,j in p for v in (i,15*j)]+[a])
        out.append([v for i,j in p for v in (j,i)]+[b])
    return fmpq_mat(out)


def reconstruct(v,n):
    assert len(v)==2*n
    return [K.from_sympy(o.S.Rational(str(v[2*j])))+rt*K.from_sympy(o.S.Rational(str(v[2*j+1])))
            for j in range(n)]


def linear():
    A,b,c=init.build()
    co,ho,Ao,D=o.named()
    cl=c[7:];w=b[7:];xx=[O-z for z in cl]
    Nr=[r[7:]for r in A[7:]]
    vq=[dot(r,[z**4 for z in co])-y**5/5 for r,y in zip(Ao,co)]
    vs=[dot(r,[z*h for z,h in zip(co,ho)])for r in Ao]
    sig=[X**5-D([z**5 for z in co]),D(vq),D(vs)]
    Q=[[val(p,x)for x in cl[:3]]for p in sig]
    def residue(p):
        H=D(p[:7])
        return [v-val(H,z)for z,v in zip(cl,p[7:])]
    Z7=independent([residue(v)for i,t,v,f in stages(A,7)])
    bm=[]
    for j in range(3,13):
        r=solve(Q,[-val(p,cl[j])for p in sig])
        z=r+[O if i==j else Z for i in range(3,13)]
        assert all(not dot(z,[val(p,x)for x in cl])for p in sig)
        bm.append(z)
    vars=[(i,j)for j in range(3,13)for i in range(j+1,13)]
    assert len(vars)==45
    E=[];bq=[];ans=None
    def defect(N,k):
        return [sum((w[i]*xx[i]**k*N[i][j]for i in range(j,13)),Z)-
                w[j]*xx[j]**(k+1)/(k+1)for j in range(13)]
    for k in range(1,7):
        dd=defect(Nr,k)
        for z in Z7:
            response=[dot(r,z)for r in bm]
            E.append([(xx[i]**k-xx[j]**k)*response[j-3]for i,j in vars])
            bq.append(-dot(dd,z))
        mat=bigmat(E,bq)
        rref,full=mat.rref()
        cols=2*len(vars)
        coeff=fmpq_mat([[mat[i,j]for j in range(cols)]for i in range(mat.nrows())]).rank()
        print("Through raw grade",k,"exact rational matrix / augmented ranks",coeff,full)
        assert full==coeff==8*k
        ar=[fmpq(0)]*cols
        for i in range(full):
            j=next(j for j in range(cols)if rref[i,j])
            ar[j]=rref[i,cols]
        ans=(k,reconstruct(ar,len(vars)))
    if ans is None:return
    k,sol=ans
    print("Highest paid consecutive degree",k,"and Z7 rank",len(Z7))
    N=[r+[Z]*(13-len(r))for r in Nr]
    for (i,j),z in zip(vars,sol):
        for k0,s in enumerate(bm[j-3]):
            N[i][k0]+=z*s/w[i]
            N[j][k0]-=z*s/w[j]
    N=[v[:i+1]for i,v in enumerate(N)]
    for i,r in enumerate(N):
        assert all(dot(r,[val(p,y)for y in cl])==(J(p,cl[i])if i>=2 else Z)
                   for p in sig)
    assert not any(defect(N,0))
    assert all(not dot(defect(N,k0),z)for k0 in range(1,k+1)for z in Z7)
    basis=[D([O if j==i else Z for j in range(7)])for i in range(7)]
    A=Ao+[[J(p,x)-dot(r,[val(p,y)for y in cl])for p in basis]+r
          for x,r in zip(cl,N)]
    assert [sum(a,Z)for a in A]==c
    assert all(sum((b[i]*A[i][j]for i in range(j,20)),Z)==b[j]*(O-c[j])for j in range(20))
    fail={}
    for i,t,v,f in stages(A,10):
        if dot(b,v)!=f/i:
            fail[i]=fail.get(i,0)+1
    print("Actual rooted failures by size through ten:",fail)
    assert fail=={10:230}
    return A,b,c


if __name__=="__main__":
    linear()
