"""Exact replay of the remaining adjacent common-center DIRK14 chart.

The coefficient field for exact checks is Q and all finite-field checks
use 65521. Large polynomial bases are generated, not stored in Git.
A work directory can be retained between runs to reuse generated bases;
every reused basis is checked against the original physical equations.
The C helpers only perform FLINT polynomial linear algebra.
"""
from argparse import ArgumentParser
from itertools import product, combinations
from math import gcd, lcm, comb
from pathlib import Path
from random import Random
import os
import runpy
import shlex
import subprocess
import tempfile
import sympy as sp
from flint import fmpz_mat, fmpz_poly, fmpq_mat, nmod_mat, nmod_poly

HERE = Path(__file__).resolve().parent
shared = runpy.run_path(str(HERE / "check-dirk14-fixed-label-primitives.py"))
X = shared["X"]
t, r = sp.symbols("t r")
mons = shared["homogeneous_monomials"]
slice_plan = shared["homogeneous_slice_plan"]
P = 65521
GRADES = [(1,1),(2,1),(2,2),(3,2),(3,3),(4,3),(4,4)]
DIMS = [17,35,53,65,69,70,70]
DEGREES = [3,3,6,6,9,12,16]
DEGREE_SUMS = [5,25,90,200,343,474,600]


def monomial_pairs(a, b):
    return list(product(mons(5,a), mons(5,b)))


def polynomial_row(coefficients):
    """Clear all rational denominators simultaneously."""
    polys = [sp.Poly(v,t,domain=sp.QQ) for v in coefficients]
    den = sp.ilcm(*[sp.denom(c) for q in polys for c in q.coeffs()])
    return {i:tuple(int(den*q.nth(d)) for d in range(q.degree()+1))
            for i,q in enumerate(polys) if not q.is_zero}


def physical_rows(a,b):
    """Physical moment rows multiplied by all bidegree complements."""
    cols = monomial_pairs(a,b)
    index = {v:i for i,v in enumerate(cols)}
    M = shared["joint_moment_rows"](X,X-1,5,5,t)
    for values in M.tolist():
        row = polynomial_row(values)
        for left,right in monomial_pairs(a-1,b-1):
            out = {}
            for j,v in row.items():
                i,k=divmod(j,5)
                u=list(left);u[i]+=1
                w=list(right);w[k]+=1
                out[index[tuple(u),tuple(w)]]=v
            yield out


def overlap_rows(Q,a,b,left):
    """Q is column-major; no change of column normalization is made."""
    chosen, overlaps = slice_plan(5,5,a,b,left)
    k=len(Q)
    rows=[]
    for j,i,j0,i0 in overlaps:
        row={j*k+c:tuple(v) for c,q in enumerate(Q) if (v:=q[i]) and any(v)}
        row.update({j0*k+c:tuple(-u for u in v) for c,q in enumerate(Q)
                    if (v:=q[i0]) and any(v)})
        rows.append(row)
    return chosen,rows


def read_exact(path):
    """Read numerator columns, signed pivot denominators and degrees."""
    with open(path) as f:
        m,k=map(int,f.readline().split())
        Q=[];ds=[];piv=[];den=[]
        for j in range(k):
            i,d,c=map(int,f.readline().split())
            col=[]
            for _ in range(m):
                v=list(map(int,f.readline().split()))
                assert v[0]==len(v)-1
                col.append(tuple(v[1:]))
            assert max((len(v)-1,l) for l,v in enumerate(col))==(d,i)
            assert c!=0 and col[i][d]==c and c%P
            Q.append(col);ds.append(d);piv.append(i);den.append(c)
        assert len(set(piv))==k and piv==sorted(piv)
        for j,(i,d) in enumerate(zip(piv,ds)):
            assert all(j==l or len(Q[l][i])-1<d for l in range(k))
        return Q,ds,piv,den


def write_modular(path,Q,den):
    with open(path,"w") as f:
        f.write(f"{len(Q[0])} {len(Q)}\n")
        norms=[pow(c,-1,P) for c in den]
        for i in range(len(Q[0])):
            for col,c in zip(Q,norms):
                q=nmod_poly([a*c%P for a in col[i]],P)
                v=q.coeffs()
                f.write(f"{len(v)} {P} "+" ".join(map(str,v))+"\n")


def read_modular(path):
    with open(path) as f:
        m,k=map(int,f.readline().split())
        Q=[[] for _ in range(k)]
        for i in range(m):
            for j in range(k):
                v=list(map(int,f.readline().split()))
                assert v[1]==P and len(v)==v[0]+2
                Q[j].append(tuple(v[2:]))
        return Q


def write_plan(path,a,b,left):
    chosen, overlaps=slice_plan(5,5,a,b,left)
    # The shared slice order is also the order of new monomials.
    with open(path,"w") as f:
        f.write(f"{len(chosen)}\n")
        for j,i in chosen:f.write(f"{j} {i}\n")
    return chosen,overlaps


def write_modular_plan(path,a,b,left):
    chosen,overlaps=slice_plan(5,5,a,b,left)
    choices={v:[v] for v in chosen}
    for j,i,j0,i0 in overlaps:
        choices[j0,i0].append((j,i))
    with open(path,"w") as f:
        f.write(f"{len(chosen)}\n")
        for v in chosen:
            ch=choices[v]
            f.write(str(len(ch))+" "+" ".join(f"{j} {i}" for j,i in ch)+"\n")


def write_generators(rows,n,D,path):
    """Find a degree-bounded rational polynomial kernel via coefficient equations.

    Independent coefficient rows are selected modulo P; all proposed
    columns are subsequently checked against the original polynomial
    equations. The polynomial column reducer only combines generators by
    Q[t] operations.
    """
    d=max(len(v)-1 for row in rows for v in row.values())
    N=n*(D+1);R=len(rows)*(d+D+1)
    coeff=nmod_mat(R,N,P)
    def terms(row,e):
        for j,v in row.items():
            for z,c in enumerate(v):
                if c and 0<=e-z<=D:
                    yield (e-z)*n+j,c
    for i,row in enumerate(rows):
        for e in range(d+D+1):
            for j,c in terms(row,e):coeff[i*(d+D+1)+e,j]=c%P
    piv,rank=coeff.transpose().rref()
    del coeff
    ids=[next(j for j in range(R) if piv[i,j]) for i in range(rank)]
    del piv
    A=fmpz_mat(rank,N)
    for i,j in enumerate(ids):
        vals=list(terms(rows[j//(d+D+1)],j%(d+D+1)))
        g=gcd(*(c for _,c in vals));assert g
        for k,c in vals:A[i,k]=c//g
    B,null=A.nullspace()
    assert null==N-rank
    print("coefficient kernel",rank,N,null,flush=True)
    with open(path,"w") as f:
        f.write(f"{n} {null}\n")
        for j in range(null):
            pols=[tuple(int(B[e*n+i,j]) for e in range(D+1)) for i in range(n)]
            g=gcd(*(c for v in pols for c in v));assert g
            for v in pols:
                v=tuple(c//g for c in v)
                e=max((i+1 for i,c in enumerate(v) if c),default=0)
                f.write(str(e)+" "+" ".join(map(str,v[:e]))+"\n")


def assert_physical(Q,a,b,modular=False):
    """Verify against all nine rows, not just the selected pivots."""
    poly=(lambda v:nmod_poly(list(v),P)) if modular else (lambda v:fmpz_poly(list(v)))
    cols=[[poly(v) for v in col] for col in Q]
    for row in physical_rows(a,b):
        rr=[(i,poly(v)) for i,v in row.items()]
        for col in cols:
            assert not sum((v*col[i] for i,v in rr),poly([]))
    print("verified all physical equations",a,b,"modular" if modular else "exact",flush=True)


class Replay:
    def __init__(self,work):
        self.work=Path(work).resolve()
        self.work.mkdir(parents=True,exist_ok=True)
        # The flags may be overridden for a non-system FLINT installation.
        flags=shlex.split(os.getenv("RK_FLINT_CFLAGS",""))
        libs=shlex.split(os.getenv("RK_FLINT_LIBS","-lflint -lgmp -lmpfr"))
        for name in ("exact_columns","modular_growth","modular_matrix"):
            src=HERE/"polynomial-kernel"/(name+".c")
            out=self.work/name
            if not out.exists() or out.stat().st_mtime<src.stat().st_mtime:
                subprocess.run([os.getenv("CC","cc"),"-O3",*flags,str(src),"-o",str(out),*libs],check=True)
    def file(self,name):
        return self.work/name
    def run(self,name,*args,**kw):
        return subprocess.run([str(self.file(name)),*map(str,args)],check=True,**kw)
    def exact_path(self,i):return self.file(f"exact-{i}.txt")
    def mod_path(self,i):return self.file(f"mod-{i}.txt")
    def exact_basis(self,i):
        path=self.exact_path(i)
        a,b=GRADES[i]
        if not path.exists():
            gen=self.file("generators.txt")
            if i<=2:
                D=(4,3,6)[i]
                write_generators(list(physical_rows(a,b)),len(monomial_pairs(a,b)),D,gen)
                self.run("exact_columns","reduce",gen,path)
            else:
                old,_,_,_=self.exact_basis(i-1)
                aa,bb=GRADES[i-1];left=a>aa
                chosen,rows=overlap_rows(old,aa,bb,left)
                D=DEGREES[i]
                write_generators(rows,5*len(old),D,gen)
                B=self.file("overlap-basis.txt")
                self.run("exact_columns","reduce",gen,B)
                plan=self.file("compose-plan.txt")
                write_plan(plan,aa,bb,left)
                raw=self.file("raw-composed.txt")
                self.run("exact_columns","compose",plan,self.exact_path(i-1),B,raw)
                self.run("exact_columns","reduce",raw,path)
        Q,ds,piv,den=read_exact(path)
        assert len(Q)==DIMS[i] and max(ds)==DEGREES[i] and sum(ds)==DEGREE_SUMS[i]
        assert_physical(Q,a,b)
        return Q,ds,piv,den
    def modular_basis(self,i):
        path=self.mod_path(i)
        if not path.exists():
            if i<=4:
                Q,_,_,den=self.exact_basis(i)
                write_modular(path,Q,den)
            else:
                self.modular_basis(i-1)
                a,b=GRADES[i-1]
                plan=self.file("modular-plan.txt")
                write_modular_plan(plan,a,b,GRADES[i][0]>a)
                self.run("modular_growth",P,DEGREES[i],DIMS[i],self.mod_path(i-1),plan,path)
        Q=read_modular(path)
        ds=[max(len(v)-1 for v in col) for col in Q]
        piv=[max((len(v)-1,j) for j,v in enumerate(col))[1] for col in Q]
        assert len(Q)==DIMS[i] and sum(ds)==DEGREE_SUMS[i]
        assert len(set(piv))==len(Q)
        assert_physical(Q,*GRADES[i],modular=True)
        return Q,ds,piv


def evaluate(rows,n,z):
    values=nmod_mat(len(rows),n,P)
    degree=max((len(v) for row in rows for v in row.values()),default=1)
    powers=[pow(z,d,P) for d in range(degree)]
    for i,row in enumerate(rows):
        for j,v in row.items():
            values[i,j]=sum(c*powers[d] for d,c in enumerate(v))%P
    return values


def pivot_indices(A):
    R,k=A.rref()
    return [next(j for j in range(A.ncols()) if R[i,j]) for i in range(k)]


def select_indices(rows,n,rank,z,rp=None,cp=None,endpoint=None):
    """Row and column pivots, optionally prioritizing a finite endpoint."""
    rp=list(range(len(rows))) if rp is None else list(rp)
    cp=list(range(n)) if cp is None else list(cp)
    if endpoint is not None:
        E=evaluate(rows,n,endpoint)
        base=pivot_indices(E.transpose())
        chosen=set(base)
        rp=base+[i for i in rp if i not in chosen]
    M=evaluate(rows,n,z)
    A=nmod_mat([[M[i,j] for j in cp] for i in rp],P)
    ri=[rp[i] for i in pivot_indices(A.transpose())]
    assert len(ri)==rank
    if endpoint is not None:
        B=nmod_mat([[E[i,j] for j in range(n)] for i in ri],P)
        base=pivot_indices(B);chosen=set(base)
        cp=base+[j for j in cp if j not in chosen]
    C=nmod_mat([[M[i,j] for j in cp] for i in ri],P)
    cj=[cp[j] for j in pivot_indices(C)]
    assert len(cj)==rank
    return ri,cj


def submatrix(rows,ri,cj):
    index={v:i for i,v in enumerate(cj)}
    return [{index[j]:v for j,v in rows[i].items() if j in index} for i in ri]


def transpose_sparse(rows,n):
    result=[{} for _ in range(n)]
    for i,row in enumerate(rows):
        for j,v in row.items():result[j][i]=v
    return result


def write_sparse(path,rows,n,deg=0):
    with open(path,"w") as f:
        f.write(f"{len(rows)} {deg} {P}\n")
        assert len(rows)==n
        for row in rows:
            f.write(f"{len(row)}\n")
            for j,v in row.items():
                f.write(f"{j} {len(v)} "+" ".join(str(c%P) for c in v)+"\n")


def determinant(R,rows,deg=0,name="minor.dat"):
    path=R.file(name)
    write_sparse(path,rows,len(rows),deg)
    out=R.run("modular_matrix","det",P,path,capture_output=True,text=True)
    v=list(map(int,out.stdout.split()))
    assert v[1]==P and len(v)==v[0]+2
    return nmod_poly(v[2:],P)


def degree_preserved(data,types,F):
    """Verify equality of the exact and reduced determinant degrees."""
    gap=sum(types)-F.degree()
    assert gap>=0
    if gap:
        trans=transpose_sparse(data,len(data))
        got=shared["local_determinant_order_lower"](trans,types,"infinity",gap,P)
        assert got==gap


def endpoint_quotient(data,F,z):
    """Remove exactly the monic endpoint factor; no other factor is removed."""
    x=nmod_poly([0,1],P);root=x-z
    val=0
    while (F%root).is_zero():
        F=F//root;val+=1
    if val:
        degrees=[max(len(v)-1 for v in row.values()) for row in data]
        got=shared["local_determinant_order_lower"](data,degrees,z,val,P)
        assert got==val
    print("exact endpoint factor",z,val,flush=True)
    return F


def proper_gcd(F):
    x=nmod_poly([0,1],P)
    for root in (x,x-1):
        while (F%root).is_zero():F=F//root
    return F


def certify_basis(R,Q,ds,piv):
    """A leading-position minor preserves degree; extra minors remove roots."""
    k=len(Q);m=len(Q[0])
    rows=[{j:Q[j][i] for j in range(k) if any(Q[j][i])} for i in range(m)]
    F=determinant(R,[rows[i] for i in piv],sum(ds))
    assert F.degree()==sum(ds)
    rng=Random(20261224)
    for z in (0,1,2,3,4,32761):
        if F.degree()==0:break
        rp=list(range(m));rng.shuffle(rp)
        ri,cj=select_indices(rows,k,k,z,rp)
        F=F.gcd(determinant(R,submatrix(rows,ri,cj)))
    assert F.degree()==0
    print("basis rank stable",m,k,"sum",sum(ds),flush=True)


def certify_overlap(R,rows,types,rank,exact):
    """Ranks at all proper centers. An exact degree guard prevents
    characteristic-zero factors from degenerating in the residue field."""
    n=len(types);rng=Random(20261223);G=None
    degree_witness=False
    for i,z in enumerate((2,3,4,5,6,7,32761)):
        rp=list(range(len(rows)));cp=list(range(n))
        if i:rng.shuffle(rp);rng.shuffle(cp)
        ri,cj=select_indices(rows,n,rank,z,rp,cp)
        data=submatrix(rows,ri,cj);dd=[types[j] for j in cj]
        F=determinant(R,data,sum(dd));assert not F.is_zero()
        if exact and not degree_witness and F.degree()==sum(dd):
            degree_witness=True
        G=F if G is None else G.gcd(F)
        if proper_gcd(G).degree()==0:
            if exact and not degree_witness:
                degree_preserved(data,dd,F)
                degree_witness=True
            break
    assert proper_gcd(G).degree()==0
    if exact:
        assert degree_witness
        for z in (0,1):
            if G(z)!=0:continue
            ri,cj=select_indices(rows,n,rank,2,endpoint=z)
            F=determinant(R,submatrix(rows,ri,cj))
            H=endpoint_quotient(submatrix(rows,ri,cj),F,z)
            G=G.gcd(H)
        assert G.degree()==0
    print("overlap rank stable at proper centers",rank,"exact" if exact else "modular",flush=True)


def physical_rank_proof(R):
    base=list(physical_rows(1,1))
    certify_overlap(R,base,[1]*25,8,True)
    for i in range(5):
        Q,ds,piv,_=R.exact_basis(i)
        certify_basis(R,Q,ds,piv)
        if i<4:
            _,rows=overlap_rows(Q,*GRADES[i],GRADES[i+1][0]>GRADES[i][0])
            certify_overlap(R,rows,ds*5,5*DIMS[i]-DIMS[i+1],True)
        else:
            _,rows=overlap_rows(Q,*GRADES[i],True)
            # Same exact numerator column scaling is allowed in the residue field.
            certify_overlap(R,rows,ds*5,275,False)
    for i in (5,6):
        Q,ds,piv=R.modular_basis(i)
        certify_basis(R,Q,ds,piv)
        if i==5:
            _,rows=overlap_rows(Q,*GRADES[i],False)
            certify_overlap(R,rows,ds*5,280,False)


def primitive_minors():
    """First and second primitive compatibility, both orientations.

    Each output row is a polynomial in five model coefficients, r, t.
    Constant row denominator clearing is done before projection.
    """
    hv=sp.symbols("h0:5")
    h=sum(hv[i]*X**i for i in range(5))
    F=shared["primitive"](X*h)
    D5,D6=[sp.Poly(sp.jacobi(n,1,1,2*X-1),X).monic().as_expr()
           for n in (5,6)]
    def project2(v):
        q=sp.Poly(sp.expand(v),X)
        q=sp.Poly(sp.expand(q.as_expr()-q.nth(6)*D6),X)
        return sp.Matrix([q.nth(j) for j in range(6)])
    result=[]
    for second in (False,True):
        for reflected in (False,True):
            tc,rc=(1-t,1-r) if reflected else (t,r)
            if second:
                M=sp.Matrix.hstack(project2((X-tc)*h),
                    project2((X-tc)*X*h),project2((X-tc)*F/X),
                    project2(shared["primitive"](F)/X))
            else:
                project=lambda v:shared["jacobi_quotient"](v,D5,D6)
                M=sp.Matrix.hstack(*(project((X-tc)*X**j*h)
                                     for j in range(3)),
                                   project((X-tc)*(X-rc)*F/X))
            pols=[]
            for inds in combinations(range(M.rows),4):
                v=sp.expand(M[list(inds),:].det(method="domain-ge"))
                if reflected:
                    v=sp.expand(v.subs({hv[i]:(-1)**i*sum(
                        sp.binomial(j,i)*hv[j] for j in range(i,5))
                        for i in range(5)},simultaneous=True))
                pols.append(sp.Poly(v,*hv,r,t,domain=sp.QQ).clear_denoms()[1])
            result.append(pols)
    return result


def primitive_blocks(pols,a,b,side,degree):
    """Primitive equations in the monomial arrays, homogenized in r:s.

    Return coefficient blocks in increasing r-power, without modular
    reduction; the center coefficient tuples have increasing t-power.
    """
    idx={v:i for i,v in enumerate(monomial_pairs(a,b))}
    for pol in pols:
        co=[{} for _ in range(degree+1)]
        for ex,c in pol.terms():
            m=ex[:5];j,e=ex[-2:]
            co[j].setdefault(m,[0]*5)[e]=int(c)
        for other in mons(5,b if side==0 else a):
            yield tuple({idx[m,other] if side==0 else idx[other,m]:tuple(v)
                         for m,v in block.items()} for block in co)


def calibration_blocks(a,b):
    """Homogeneous central calibration, all bilinear complements."""
    F=[shared["primitive"](X**(i+1)) for i in range(5)]
    K=[-shared["primitive"]((X-1)*X**j) for j in range(5)]
    K=[v-v.subs(X,1) for v in K]
    cal=[sp.Poly(sp.div(F[i],X,X)[0].subs(X,t)*r**j
                 -sp.div(K[j],X-1,X)[0].subs(X,t)*r**i,r,t,domain=sp.QQ)
         for i in range(5) for j in range(5)]
    den=sp.ilcm(*[sp.denom(c) for q in cal for c in q.coeffs()])
    index={v:i for i,v in enumerate(monomial_pairs(a,b))}
    for l,w in monomial_pairs(a-1,b-1):
        blocks=[{} for _ in range(5)]
        for i,j in product(range(5),repeat=2):
            u=list(l);u[i]+=1;v=list(w);v[j]+=1
            for (d,e),c in cal[5*i+j].terms():
                key=index[tuple(u),tuple(v)]
                blocks[d].setdefault(key,[0]*6)[e]=int(c*den)
        yield tuple({j:tuple(v) for j,v in row.items()} for row in blocks)


def lift_blocks(blocks,degree):
    """Multiply homogeneous rows by every complementary root monomial."""
    for off in range(degree-len(blocks[0])+2):
        for row in blocks:
            yield tuple([{}]*off+list(row)+[{}]*(degree+1-len(row)-off))


def projected_at(rows,V,z):
    k=V.ncols();d=len(rows[0])
    A=nmod_mat(len(rows),k*d,P)
    VV=V.tolist()
    for i,blocks in enumerate(rows):
        for b,row in enumerate(blocks):
            vv=[(j,sum(c*pow(z,e,P) for e,c in enumerate(v))%P)
                for j,v in row.items()]
            for a in range(k):
                A[i,b*k+a]=sum(c*int(VV[j][a]) for j,c in vv)%P
    return A


def projected_polynomials(rows,Q,indices):
    poly=lambda v:nmod_poly(list(v),P)
    V=[[poly(v) for v in col] for col in Q]
    k=len(Q);result=[]
    for i in indices:
        row={}
        for b,block in enumerate(rows[i]):
            items=[(j,poly(v)) for j,v in block.items()]
            for a in range(k):
                q=sum((v*V[a][j] for j,v in items),poly([]))
                if q:row[b*k+a]=tuple(map(int,q.coeffs()))
        result.append(row)
    return result


def eval_basis(Q,z):
    return nmod_mat([[sum(c*pow(z,e,P) for e,c in enumerate(col[i]))%P
                      for col in Q] for i in range(len(Q[0]))],P)


def select_projected(rows,Q,centers):
    rng=Random(20261223)
    n=len(Q)*len(rows[0])
    for i,z in enumerate(centers):
        V=eval_basis(Q,z);A=projected_at(rows,V,z)
        perm=list(range(len(rows)))
        if i:rng.shuffle(perm)
        B=nmod_mat([[A[j,a] for a in range(n)] for j in perm],P)
        inds=pivot_indices(B.transpose());assert len(inds)==n
        yield projected_polynomials(rows,Q,[perm[j] for j in inds])


def proper_residue_proof(R,pols):
    Q,_,_=R.modular_basis(6)
    first=list(primitive_blocks(pols[0],4,4,0,1))
    first+=list(primitive_blocks(pols[1],4,4,1,1))
    second=list(primitive_blocks(pols[2],4,4,0,0))
    second+=list(primitive_blocks(pols[3],4,4,1,0))
    rows=list(lift_blocks(first,1))+list(lift_blocks(second,1))
    G=None;degrees=[]
    for matrix in select_projected(rows,Q,(2,3,4,5)):
        F=determinant(R,matrix);assert not F.is_zero()
        degrees.append(F.degree());G=F if G is None else G.gcd(F)
    assert degrees==[1650,1698,1700,1697] and G.degree()==1285
    print("primitive determinant degrees",degrees,"gcd",G.degree(),flush=True)
    proper_path=R.file("residue-gcd.txt")
    with open(proper_path,"w") as f:
        c=G.coeffs();f.write(str(len(c))+" "+" ".join(map(str,c))+"\n")
    rows=list(calibration_blocks(4,4))
    rows+=list(lift_blocks(first,4))+list(lift_blocks(second,4))
    paths=[]
    for j,M in enumerate(select_projected(rows,Q,(2,3))):
        path=R.file(f"calibrated-{j}.dat");write_sparse(path,M,350)
        paths.append(path)
    out=R.run("modular_matrix","rank",P,proper_path,*paths,capture_output=True,text=True)
    print(out.stdout,flush=True)
    assert "proper factors checked: 34" in out.stdout


WEIGHTS=((1,2,3,5,7),(11,13,17,19,23))


def mod_nullspace(A):
    B,k=A.nullspace()
    return nmod_mat([[B[i,j] for j in range(k)] for i in range(A.ncols())],P)


def slice_projection(Q,left):
    """Keep the compatible slice coordinates, as well as monomial values."""
    chosen,overlaps=slice_plan(5,5,3,3,left)
    k=Q.ncols();A=nmod_mat(len(overlaps),5*k,P)
    for i,(j,l,j0,l0) in enumerate(overlaps):
        for c in range(k):
            A[i,j*k+c]=Q[l,c];A[i,j0*k+c]=-Q[l0,c]
    B=mod_nullspace(A);assert B.ncols()==70
    blocks=[Q*nmod_mat([[B[j*k+i,c] for c in range(70)] for i in range(k)],P)
            for j in range(5)]
    V=nmod_mat([[blocks[j][i,a] for a in range(70)] for j,i in chosen],P)
    w=WEIGHTS[0 if left else 1]
    H=nmod_mat([[sum(w[j]*int(B[j*k+i,a]) for j in range(5))%P
                 for a in range(70)] for i in range(k)],P)
    return V,H


def side_rows(pols,side):
    a,b=(4,3) if side==0 else (3,4)
    first=list(primitive_blocks(pols[side],a,b,side,1))
    second=list(primitive_blocks(pols[2+side],a,b,side,0))
    # This order is immaterial for rank but fixed for endpoint row indices.
    return [(off,row) for row in first for off in range(2)]+[
            (off,row) for row in second for off in range(3)]


def infinity_proof(R,pols):
    Q,ds,_,_=R.exact_basis(4)
    leading=nmod_mat([[int(col[i][d])%P if len(col[i])>d else 0
                      for col,d in zip(Q,ds)] for i in range(len(Q[0]))],P)
    assert leading.rank()==69
    rows=[];types=[];H=[]
    for side in (0,1):
        V,Z=slice_projection(leading,side==0);H.append(Z)
        VV=V.tolist()
        side_data=side_rows(pols,side)
        for off,blocks in side_data:
            row=[0]*420
            td=4 if len(blocks)==2 else 3
            for b,part in enumerate(blocks):
                rr=[(j,v[td]%P) for j,v in part.items() if len(v)>td and v[td]]
                ix=side*210+(off+b)*70
                row[ix:ix+70]=[sum(c*int(VV[j][a]) for j,c in rr)%P for a in range(70)]
            rows.append(row);types.append(td)
    for off in range(3):
        for i in range(69):
            row=[0]*420
            row[off*70:(off+1)*70]=[int(H[0][i,j]) for j in range(70)]
            row[210+off*70:210+(off+1)*70]=[-int(H[1][i,j]) for j in range(70)]
            rows.append(row);types.append(0)
    inds=pivot_indices(nmod_mat(rows,P).transpose())
    assert len(inds)==420
    degree=30*sum(ds)+sum(types[i] for i in inds)
    assert degree==11220
    print("degree-preserving joint determinant",degree,flush=True)


# A square local row selection found by finite-field Taylor elimination.
# The exact guard below does not trust its rank: all dependencies are checked.
ENDPOINT_ROWS = (
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14,
    15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29,
    30, 31, 32, 33, 36, 37, 38, 39, 58, 59, 68, 69, 70, 71, 72,
    73, 74, 75, 140, 141, 142, 143, 144, 145, 146, 147, 210, 211, 280, 281,
    350, 351, 352, 353, 354, 359, 360, 361, 368, 377, 378, 379, 407, 408, 452,
    1925, 1926, 1927, 1928, 1929, 1930, 1931, 1932, 1933, 1934, 1937, 1938, 1939, 1940, 1941,
    1942, 1943, 1944, 1945, 1946, 1947, 1948, 1955, 1956, 1963, 1964, 1965, 1966, 1969, 1970,
    1983, 1984, 1993, 1994, 2275, 2276, 2277, 2278, 2279, 2280, 2281, 2282, 2283, 2284, 2285,
    2286, 2290, 2293, 2294, 2295, 2299, 2302, 2303, 2304, 2320, 2321, 2322, 2332, 2333, 2334,
    2377, 2378, 2379, 3850, 3851, 3852, 3853, 3854, 3855, 3856, 3857, 3858, 3859, 3860, 3861,
    3862, 3863, 3864, 3865, 3866, 3867, 3868, 3869, 3870, 3871, 3872, 3873, 3874, 3875, 3876,
    3877, 3878, 3879, 3880, 3881, 3882, 3883, 3884, 3885, 3886, 3887, 3888, 3889, 3890, 3891,
    3892, 3893, 3894, 3895, 3896, 3897, 3898, 3899, 3900, 3901, 3902, 3903, 3904, 3905, 3906,
    3907, 3908, 3909, 3910, 3911, 3912, 3913, 3914, 3915, 3916, 3917, 3918, 3919, 3920, 3921,
    3922, 3923, 3924, 3925, 3926, 3927, 3928, 3929, 3930, 3931, 3932, 3933, 3934, 3935, 3936,
    3937, 3938, 3939, 3940, 3941, 3942, 3943, 3944, 3945, 3946, 3947, 3948, 3949, 3950, 3951,
    3952, 3953, 3954, 3955, 3956, 3957, 3958, 3959, 3960, 3961, 3962, 3963, 3964, 3965, 3966,
    3967, 3972, 3973, 3974, 3975, 3976, 3977, 3978, 3979, 3980, 3981, 3982, 3983, 3984, 3985,
    3986, 3987, 3988, 3989, 3990, 3991, 3992, 3993, 3994, 3995, 3996, 3997, 3998, 3999, 4000,
    4001, 4002, 4003, 4004, 4005, 4006, 4007, 4008, 4009, 4010, 4011, 4012, 4013, 4014, 4015,
    4016, 4017, 4018, 4019, 4020, 4021, 4022, 4023, 4024, 4025, 4026, 4027, 4028, 4029, 4030,
    4031, 4032, 4041, 4042, 4043, 4044, 4045, 4046, 4047, 4048, 4049, 4050, 4051, 4052, 4053,
    4054, 4055, 4056, 212, 213, 214, 215, 2362, 2363, 2364, 3968, 4033, 34, 35, 40,
    41, 76, 77, 78, 1961, 1975, 1985, 1986, 1991, 2300, 2301, 2329, 3969, 42, 43,
    79, 80, 148, 149, 150, 151, 1949, 1962, 2291, 2292, 2317, 2330, 2331, 3970, 44,
    45, 46, 47, 48, 49, 50, 51, 81, 82, 83, 1950, 1953, 1957, 1976, 1987,
    1988, 2296, 2297, 2318, 2319, 52, 53, 54, 84, 1935, 1989, 2298, 55, 56, 57,
    60, 61, 62, 63, 85, 86, 87, 1954, 1958, 64, 1936, 65, 1951, 1959, 1952,
)


def local_saturation(R,truncate=False):
    """Saturate polynomial or truncated-series rows at the center zero.

    Select a constant-term row basis modulo P, verify every dependency
    over Q, subtract it, and divide each dependent row by the parameter.
    For truncated jets the available order drops by one each iteration.
    In that case also check every constant scaling is a P-unit: the
    accumulated valuation is then exact when full constant rank is reached.
    """
    m=len(R);n=len(R[0][0]);val=0;ranks=[]
    while True:
        if truncate:
            for i,row in enumerate(R):
                g=gcd(*(v for a in row for v in a));assert g and g%P
                if g!=1:R[i]=[[v//g for v in a] for a in row]
        L=[row[0] for row in R]
        bi=pivot_indices(nmod_mat(L,P).transpose())
        rank=len(bi);ranks.append(rank)
        print("local rank",rank,"valuation",val,flush=True)
        if rank==m:
            return R,val,ranks
        de=[i for i in range(m) if i not in set(bi)]
        BA=[L[i] for i in bi];DA=[L[i] for i in de]
        ci=pivot_indices(nmod_mat(BA,P));assert len(ci)==rank
        CC=fmpq_mat([[row[j] for j in ci] for row in BA]).transpose().solve(
            fmpq_mat([[row[j] for j in ci] for row in DA]).transpose()).transpose()
        den=[lcm(*(int(CC[i,j].denominator) for j in range(rank)))
             for i in range(len(de))]
        assert all(x%P for x in den)
        CI=fmpz_mat([[int(CC[i,j]*den[i]) for j in range(rank)] for i in range(len(de))])
        chk=CI*fmpz_mat(BA)
        assert all(chk[i,j]==den[i]*DA[i][j]
                   for i in range(len(de)) for j in range(n))
        assert len(R[0])>1
        new=[[] for _ in de]
        for e in range(1,len(R[0])):
            prod=CI*fmpz_mat([R[i][e] for i in bi])
            for i,di in enumerate(de):
                new[i].append([int(den[i]*R[di][e][j]-prod[i,j]) for j in range(n)])
        for i,di in enumerate(de):
            if truncate:
                R[di]=new[i]
            else:
                g=gcd(*(v for a in new[i] for v in a));assert g
                R[di]=[[v//g for v in a] for a in new[i]]+[[0]*n]
        if truncate:
            for i in bi:R[i]=R[i][:-1]
        val+=len(de)


def primitive_matrix(M,d):
    """A rational matrix represented by one positive scalar denominator."""
    g=abs(d)
    if g>1:
        for x in M.entries():
            if g==1:break
            g=gcd(g,int(x))
    if g>1:
        M=fmpz_mat(M.nrows(),M.ncols(),[int(v)//g for v in M.entries()])
        d//=g
    return M,d


def integerize(A):
    d=lcm(*(int(v.denominator) for v in A.entries()))
    return primitive_matrix(fmpz_mat(A.nrows(),A.ncols(),[int(v*d) for v in A.entries()]),d)


def add_fraction_matrices(terms,m,n):
    d=lcm(*(den for A,den in terms)) if terms else 1
    M=fmpz_mat(m,n)
    for A,den in terms:M+=A*(d//den)
    return primitive_matrix(M,d)


def normalized_endpoint_kernel(Q,qs,side,D):
    """Endpoint-regular local kernel in physical monomial coordinates."""
    k=69;n=345;nk=70
    chosen,rows=overlap_rows(Q,3,3,side==0)
    ri,_=select_indices(rows,n,275,2,endpoint=0)
    deg=max(len(v)-1 for c in Q for v in c)
    R=[]
    for i in ri:
        row=[[0]*n for _ in range(deg+1)]
        for j,v in rows[i].items():
            for e,c in enumerate(v):row[e][j]=c
        R.append(row)
    R,val,_=local_saturation(R)
    assert val==(21,33)[side]
    E=nmod_mat([row[0] for row in R],P)
    ci=pivot_indices(E);assert len(ci)==275
    free=[j for j in range(n) if j not in set(ci)]
    A0=nmod_mat([[E[i,j] for j in ci] for i in range(275)],P)
    F0=nmod_mat([[E[i,j] for j in free] for i in range(275)],P)
    coeff=-A0.inv()*F0;Z=nmod_mat(n,nk,P)
    for i,j in enumerate(ci):
        for l in range(nk):Z[j,l]=coeff[i,l]
    for i,j in enumerate(free):Z[j,i]=1
    q=nmod_mat([[v%P for v in row] for row in qs[0].tolist()],P)
    Bl=[q*nmod_mat([[Z[j*k+i,l] for l in range(nk)] for i in range(k)],P)
        for j in range(5)]
    V=nmod_mat([[Bl[j][i,l] for l in range(nk)] for j,i in chosen],P)
    piv=pivot_indices(V.transpose());assert len(piv)==nk
    # The selected physical monomial coordinates are prescribed to be the identity.
    for ii in piv:
        j,i=chosen[ii];row=[[0]*n for _ in range(len(R[0]))]
        for l in range(k):
            for d,c in enumerate(Q[l][i]):row[d][j*k+l]=c
        R.append(row)
    A=[fmpz_mat([row[d] for row in R]) for d in range(len(R[0]))]
    Inv,den=integerize(fmpq_mat(A[0]).inv())
    assert den%P and Inv*A[0]==fmpz_mat([[den*int(i==j) for j in range(n)] for i in range(n)])
    M=fmpz_mat([[int(i==j+n-nk) for j in range(nk)] for i in range(n)])
    B=[primitive_matrix(Inv*M,den)]
    for d in range(1,D+1):
        W,wd=add_fraction_matrices([(A[e]*B[d-e][0],B[d-e][1])
                                    for e in range(1,min(d,len(A)-1)+1)],n,nk)
        B.append(primitive_matrix(-Inv*W,den*wd))
        assert B[-1][1]%P
    print("endpoint-normalized kernel jets",side,D,flush=True)
    return B,chosen


def endpoint_components(Q,qs,side,D,specs):
    """Stream one side's selected projected Taylor rows.

    Only needed physical monomial rows are assembled per jet. The
    output is one 70-column component per selected root-offset block.
    """
    k=69;nk=70;n=345;m=qs[0].nrows()
    B,chosen=normalized_endpoint_kernel(Q,qs,side,D)
    terms=[]
    for i,(ss,off,parts) in enumerate(specs):
        if ss==2:terms.append((i,off,None,parts))
        elif ss==side:
            for j,part in enumerate(parts):terms.append((i,off+j,part,None))
    nt=len(terms)
    needed=sorted({i for _,_,part,_ in terms if part is not None for i in part})
    choose={i:j for j,i in enumerate(needed)}
    coefficients=[]
    for e in range(5):
        M=fmpz_mat(nt,len(needed))
        for i,(_,_,part,_) in enumerate(terms):
            if part is not None:
                for j,v in part.items():M[i,choose[j]]=v[e] if e<len(v) else 0
        coefficients.append(M)
    out=[[] for _ in range(D+1)]
    for d in range(D+1):
        accum=[]
        for jj in range(5):
            wanted=[(choose[i],chosen[i][1]) for i in needed if chosen[i][0]==jj]
            if not wanted:continue
            summands=[]
            for e in range(min(d,len(qs)-1)+1):
                Bb=fmpz_mat([[B[d-e][0][jj*k+i,l] for l in range(nk)] for i in range(k)])
                Qsub=fmpz_mat([[qs[e][i,l] for l in range(k)] for _,i in wanted])
                summands.append((Qsub*Bb,B[d-e][1]))
            Z,zd=add_fraction_matrices(summands,len(wanted),nk)
            Z0=fmpz_mat(len(needed),nk)
            for i,(j,_) in enumerate(wanted):
                for a in range(nk):Z0[j,a]=Z[i,a]
            accum.append((Z0,zd))
        V,vd=add_fraction_matrices(accum,len(needed),nk)
        for e in range(min(4,D-d)+1):
            out[d+e].append(primitive_matrix(coefficients[e]*V,vd))
        # Common-slice equalities in the original Q3 coordinates.
        M,md=B[d];Z=fmpz_mat(nt,nk)
        weights=tuple(w if side==0 else -w for w in WEIGHTS[side])
        for i,(_,_,part,j) in enumerate(terms):
            if part is None:
                for a in range(nk):Z[i,a]=sum(w*M[l*k+j,a] for l,w in enumerate(weights))
        out[d].append(primitive_matrix(Z,md))
        out[d]=[add_fraction_matrices(out[d],nt,nk)]
        for e in range(d+1,min(D,d+4)+1):
            if len(out[e])>1:out[e]=[add_fraction_matrices(out[e],nt,nk)]
        print("projected endpoint jet",side,d,flush=True)
    return [(i,j) for i,j,_,_ in terms],[z[0] for z in out]


def endpoint_proof(R,pols):
    Q,_,_,_=R.exact_basis(4)
    k=69;nk=70;N=420;D=10;m=len(Q[0])
    all_specs=[(side,off,parts) for side in (0,1)
               for off,parts in side_rows(pols,side)]
    all_specs += [(2,j,i) for j in range(3) for i in range(k)]
    assert len(all_specs)==4057 and len(set(ENDPOINT_ROWS))==N
    specs=[all_specs[i] for i in ENDPOINT_ROWS]
    qs=[fmpz_mat([[Q[j][i][d] if len(Q[j][i])>d else 0 for j in range(k)]
                  for i in range(m)]) for d in range(10)]
    sides=[endpoint_components(Q,qs,side,D,specs) for side in (0,1)]
    # Scale Taylor rows by prime-to-P common denominators. The scaling
    # cannot change either the exact local order or the reduced one.
    ds=[lcm(*(den for M,den in V)) for _,V in sides]
    assert all(d%P for d in ds)
    rowden=[lcm(*ds) if s[0]==2 else ds[s[0]] for s in specs]
    rows=[[[0]*N for _ in range(D+1)] for _ in range(N)]
    for side,(terms,V) in enumerate(sides):
        for d,(M,den) in enumerate(V):
            for j,(i,off) in enumerate(terms):
                scale=rowden[i]//den;ix=side*210+off*nk
                rows[i][d][ix:ix+nk]=[int(M[j,a])*scale for a in range(nk)]
    del sides
    _,val,ranks=local_saturation(rows,truncate=True)
    assert val==328 and ranks==[333,342,358,374,395,402,414,416,419,419,420]
    print("EXACT ENDPOINT GUARD SUCCESS 0 valuation 328",flush=True)


def main():
    from flint import ctx
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--work-dir",type=Path,
        help="Retain generated bases and helper binaries here (default: temporary)")
    parser.add_argument("--part",choices=("all","physical","residue","infinity","endpoint"),
                        default="all",help="Run a single proof component for development")
    parser.add_argument("--threads",type=int,default=4)
    args=parser.parse_args();ctx.threads=args.threads
    def run(work):
        R=Replay(work)
        if args.part in ("all","physical"):physical_rank_proof(R)
        if args.part!="physical":pols=primitive_minors()
        if args.part in ("all","infinity"):infinity_proof(R,pols)
        if args.part in ("all","residue"):proper_residue_proof(R,pols)
        if args.part in ("all","endpoint"):endpoint_proof(R,pols)
        if args.part=="all":
            print("Adjacent common-center shared-root chart excluded in characteristic zero.")
    if args.work_dir is not None:run(args.work_dir)
    else:
        with tempfile.TemporaryDirectory(prefix="rk-shared-center-") as path:run(path)


if __name__=="__main__":
    main()
