"""Guarded exact projection for the zero-correction five-split scalar chart.

The large determinant is never reconstructed over ZZ.  Its degree and
selected local valuations are certified by exact block row operations.
The modular common divisor then has no unaccounted-for factors.
"""
from itertools import permutations
from pathlib import Path
import ctypes as C
import ctypes.util
import math
import runpy

from flint import fmpz_poly, nmod_poly, fmpz_mat, nmod_mat

m = runpy.run_path(str(Path(__file__).with_name("check-dirk14-fixed-label-primitives.py")))
P0 = 65537
Q4 = [[3,-32,108,-144,66], [1,-12,45,-66,33],
      [3,-40,165,-264,143], [15,-220,990,-1716,1001]]
GUARDS = [
    [0,1], [1,7], [-1,2], [14,9], [-48,375,-880,660],
    [3,-44,187,-286,143], [-3,75,-550,1650,-2145,1001],
    [-28,350,-1540,3080,-2860,1001],
    [-91854,4975425,-116424945,1576648395,-13926717585,85459045617,
     -377391886575,1221482555370,-2916319997360,5122025044895,
     -6543811888185,5953942204925,-3722113994885,1502544158115,
     -347468896775,34102102034],
    [5,17],
    [16947,-421575,4375035,-24966095,87170270,-195544173,
     286705925,-272506520,161554965,-54394340,8016008],
]


def exponents(m):
    out=[0,0,0]
    if m!="1":
        for part in m.split("*"):
            out["qrt".index(part[0])]=int(part.split("^")[1]) if "^" in part else 1
    return tuple(out)


class Algebra:
    """Finite-algebra arithmetic over QQ(x), or its good prime reduction."""
    def __init__(self,mons,matrices,prime=None):
        self.p=prime
        self.mons=[exponents(m) for m in mons]
        self.n=n=len(mons)
        assert mons[-1]=="1"
        self.P=(lambda a:nmod_poly(a,prime)) if prime else fmpz_poly
        self.z,self.o=self.P([]),self.P([1])
        self.zero=([self.z]*n,self.o)
        self.one=([self.z]*(n-1)+[self.o],self.o)
        raws={}
        L=self.o
        for tag,entries in matrices.items():
            rows=[[] for _ in range(n)]
            for i,j,a,b in entries:
                if i==n-1 and j<n-1:assert not a
                a,b=self.P(list(map(int,a))),self.P(list(map(int,b)))
                assert b
                rows[i].append((j,a,b));L=L*b//L.gcd(b)
            raws[tag]=rows
        self.L=L
        self.mats={tag:[[(j,a*(L//b)) for j,a,b in row] for row in rows]
                   for tag,rows in raws.items()}
        self.cache={(0,0,0):self.one}
        exps={tuple(a+b for a,b in zip(e,f)) for e in self.mons for f in self.mons}
        prods={e:self.rec(e) for e in exps};D=self.o
        for _,d in prods.values():D=D*d//D.gcd(d)
        self.table_den=D
        self.table={e:[a*(D//d) for a in v] for e,(v,d) in prods.items()}

    def norm(self,v,d):
        if not any(v):return self.zero
        g=d
        for a in v:
            if a:g=g.gcd(a)
            if g==self.o:break
        if g!=self.o:v=[a//g for a in v];d=d//g
        if not self.p and d.leading_coefficient()<0:v=[-a for a in v];d=-d
        return v,d

    def add(self,a,b):
        u,d=a;v,e=b;g=d.gcd(e);l=e//g;r=d//g
        return self.norm([s*l+t*r for s,t in zip(u,v)],d*l)

    def neg(self,a):return ([-v for v in a[0]],a[1])
    def sub(self,a,b):return self.add(a,self.neg(b))

    def vmul(self,a,tag):
        v,d=a
        return self.norm([sum((c*v[j] for j,c in row if v[j]),self.z)
                          for row in self.mats[tag]],d*self.L)

    def rec(self,e):
        if e not in self.cache:
            j=next(i for i in range(3) if e[i]);f=list(e);f[j]-=1
            self.cache[e]=self.vmul(self.rec(tuple(f)),"qrt"[j])
        return self.cache[e]

    def mul(self,a,b):
        if not any(a[0]) or not any(b[0]):return self.zero
        cs={}
        for e,v in zip(self.mons,a[0]):
            if not v:continue
            for f,w in zip(self.mons,b[0]):
                if not w:continue
                g=tuple(i+j for i,j in zip(e,f))
                cs[g]=cs.get(g,self.z)+v*w
        out=[self.z]*self.n
        for e,c in cs.items():
            if c:out=[a+b*c for a,b in zip(out,self.table[e])]
        return self.norm(out,a[1]*b[1]*self.table_den)

    def eval(self,P):
        terms=P.to_dict()
        if not terms:return self.zero
        den=1 if self.p else math.lcm(*(int(c.denominator) for c in terms.values()))
        cs={}
        for e,c in terms.items():
            t=cs.setdefault(e[:3],[]);i=e[3]
            t.extend([0]*max(0,i+1-len(t)))
            t[i]+=int(c.numerator)*pow(int(c.denominator),-1,self.p) if self.p else int(c*den)
        recs={e:(self.P(c),*self.rec(e)) for e,c in cs.items()}
        D=self.o
        for c,v,d in recs.values():D=D*d//D.gcd(d)
        out=[self.z]*self.n
        for c,v,d in recs.values():
            u=c*(D//d);out=[a+b*u for a,b in zip(out,v)]
        return self.norm(out,D*den)

    def horner_homogeneous(self,cs,u,v):
        U,V=self.eval(u),self.eval(v);E=self.zero;W=self.one
        for c in cs:E=self.add(self.mul(E,U),self.mul(self.eval(c),W));W=self.mul(W,V)
        return E

    def det4(self,cols):
        A=[[self.eval(cols[j][i]) for j in range(4)] for i in range(4)]
        def wedge(i,j,k,l):return self.sub(self.mul(A[i][k],A[j][l]),self.mul(A[j][k],A[i][l]))
        out=self.zero
        for i,j in __import__("itertools").combinations(range(4),2):
            k,l=[v for v in range(4) if v not in (i,j)]
            a=self.mul(wedge(i,j,0,1),wedge(k,l,2,3))
            out=self.add(out,a if (i+j-1)%2==0 else self.neg(a))
        return out

    def restricted_integer(self,E):
        """Clear individual column denominators; all are supported on guards."""
        cache={(0,0,0):E}
        def col(e):
            if e not in cache:
                j=next(i for i in range(3) if e[i]);r=list(e);r[j]-=1
                cache[e]=self.vmul(col(tuple(r)),"qrt"[j])
            return cache[e]
        cols=[col(e) for e in self.mons[:-1]]
        assert all(not v[-1] for v,d in cols)
        return [[v[i] for v,d in cols] for i in range(self.n-1)], [d for v,d in cols]


def normalize_matrix(A):
    n=len(A);content=[]
    for i,row in enumerate(A):
        g=row[0]
        for a in row[1:]:g=g.gcd(a)
        assert g;content.append(g);A[i]=[a//g for a in row]
    for j in range(n):
        g=A[0][j]
        for i in range(1,n):g=g.gcd(A[i][j])
        assert g;content.append(g)
        for i in range(n):A[i][j]=A[i][j]//g
    return A,content


def modular_det(A,p=P0):
    """Native FLINT polynomial determinant, with a portable Bareiss fallback."""
    n=len(A)
    import flint
    here=Path(flint.__file__).resolve().parent.parent
    libs=list((here/"python_flint.libs").glob("*flint*.so*"))
    names=[str(f) for f in libs]+[ctypes.util.find_library("flint")]
    lib=None
    for name in names:
        if not name:continue
        try:
            lib=C.CDLL(name)
            getattr(lib,"nmod_poly_mat_det")
            break
        except (OSError,AttributeError):lib=None
    if lib is None:
        B=[row[:] for row in A];prev=nmod_poly([1],p);sign=1
        for k in range(n-1):
            if not B[k][k]:
                i=next(i for i in range(k+1,n) if B[i][k]);B[k],B[i]=B[i],B[k];sign=-sign
            u=B[k][k]
            for i in range(k+1,n):
                for j in range(k+1,n):
                    B[i][j],e=divmod(u*B[i][j]-B[i][k]*B[k][j],prev);assert not e
                B[i][k]=nmod_poly([],p)
            prev=u
        return B[-1][-1]*sign
    def bind(name,args,r=None):
        f=getattr(lib,name);f.argtypes=args;f.restype=r;return f
    ptr=C.c_void_p;sl=C.c_long;ul=C.c_ulong
    init=bind("nmod_poly_mat_init",[ptr,sl,sl,ul])
    clear=bind("nmod_poly_mat_clear",[ptr])
    entry=bind("nmod_poly_mat_entry",[ptr,sl,sl],ptr)
    pinit=bind("nmod_poly_init",[ptr,ul]);pclear=bind("nmod_poly_clear",[ptr])
    pset=bind("nmod_poly_set_coeff_ui",[ptr,sl,ul]);pget=bind("nmod_poly_get_coeff_ui",[ptr,sl],ul)
    pdeg=bind("nmod_poly_degree",[ptr],sl);det=bind("nmod_poly_mat_det",[ptr,ptr])
    B=C.create_string_buffer(256);v=C.create_string_buffer(256)
    init(B,n,n,p);pinit(v,p)
    try:
        for i,row in enumerate(A):
            for j,a in enumerate(row):
                e=entry(B,i,j)
                for k,c in enumerate(a):
                    if c:pset(e,k,int(c))
        det(v,B)
        return nmod_poly([pget(v,k) for k in range(pdeg(v)+1)],p)
    finally:
        clear(B);pclear(v)


def product(xs,one):
    for x in xs:one*=x
    return one


def valuation(a,g):
    assert a and g.degree()>0
    k=0
    while not (a%g):a=a//g;k+=1
    return k


def primitive_row(row):
    c=math.gcd(*(int(v.content()) for v in row))
    return [v//c for v in row] if c>1 else row


def local_block_valuation(A,G,prec,p,root,label,solve_field=False):
    """Exact block row operations at a monic irreducible polynomial G.

    A unit row change is certified by exact nullspace and a good residue
    rank; division of its dependent rows by G counts determinant factors.
    """
    n=len(A);d=G.degree();Z=fmpz_poly();M=G**prec
    A=[primitive_row([a%M for a in row]) for row in A]
    X=fmpz_poly([0,1]);powers=[X**k%G for k in range(d)]
    total=0;iterations=0
    def ev(v):return int(nmod_poly(list(map(int,v)),p)(root)) if v else 0
    while True:
        C=[[v%G for v in row] for row in A]
        R,r=nmod_mat([[ev(C[j][i]) for j in range(n)] for i in range(n)],p).rref()
        if r==n:break
        inds=[next(j for j in range(n) if R[i,j]) for i in range(r)]
        if d==1:
            B=fmpz_mat([[int(C[j][i][0]) if C[j][i] else 0 for j in range(n)] for i in range(n)])
            K,kdim=B.nullspace();assert kdim==n-r
            ws=[]
            for j in range(kdim):
                w=[int(K[i,j]) for i in range(n)];c=math.gcd(*w)
                ws.append([fmpz_poly([v//c]) for v in w])
        elif solve_field:
            # The smaller exact square solve is useful at the two
            # quintic guards. Verify dependencies on every column.
            D,r0=nmod_mat([[ev(C[i][j]) for j in range(n)] for i in inds],p).rref()
            assert r0==r
            jnds=[next(j for j in range(n) if D[i,j]) for i in range(r)]
            other=[i for i in range(n) if i not in inds]
            B=[[0]*(r*d) for _ in range(r*d)]
            for u,i in enumerate(inds):
                for v,j in enumerate(jnds):
                    for k in range(d):
                        w=C[i][j]*powers[k]%G
                        for l,c in enumerate(w):B[v*d+l][u*d+k]=int(c)
            RHS=[[0]*len(other) for _ in range(r*d)]
            for k,i in enumerate(other):
                for v,j in enumerate(jnds):
                    for l,c in enumerate(C[i][j]):RHS[v*d+l][k]=int(c)
            if r:W=fmpz_mat(B).solve(fmpz_mat(RHS))
            ws=[]
            for k,i in enumerate(other):
                den=math.lcm(*(int(W[j,k].denominator) for j in range(r*d))) if r else 1
                w=[fmpz_poly() for _ in range(n)]
                w[i]=fmpz_poly([den])
                for u,j in enumerate(inds):
                    w[j]=fmpz_poly([-int(W[u*d+l,k]*den) for l in range(d)])
                assert all(not sum((w[j]*C[j][l] for j in range(n) if w[j]),Z)%G
                           for l in range(n))
                ws.append(w)
        else:
            # Restrict scalars from QQ[X]/G to QQ.  The exact nullspace
            # rank must be d times the residue nullity, not merely modular.
            B=[[0]*(n*d) for _ in range(n*d)]
            for i,row in enumerate(C):
                for j,v in enumerate(row):
                    if not v:continue
                    for k in range(d):
                        w=v*powers[k]%G
                        for l,c in enumerate(w):B[j*d+l][i*d+k]=int(c)
            K,kdim=fmpz_mat(B).nullspace();del B
            assert kdim==d*(n-r)
            ws=[]
            for j in range(kdim):
                w=[int(K[i,j]) for i in range(n*d)];c=math.gcd(*w);w=[v//c for v in w]
                ws.append([fmpz_poly(w[i*d:(i+1)*d]) for i in range(n)])
        if d==1 or solve_field:
            deps=range(len(ws))
        else:
            R2,r2=nmod_mat([[ev(w[i]) for w in ws] for i in range(n)],p).rref()
            assert r2==n-r
            deps=[next(j for j in range(len(ws)) if R2[i,j]) for i in range(r2)]
        assert prec>1
        if d==1 or solve_field:
            deps=range(len(ws))
        else:
            R2,r2=nmod_mat([[ev(w[i]) for w in ws] for i in range(n)],p).rref()
            assert r2==n-r
            deps=[next(j for j in range(len(ws)) if R2[i,j]) for i in range(r2)]
        out=[A[i] for i in inds]
        for t in deps:
            w=ws[t];supp=[i for i,v in enumerate(w) if v]
            row=[sum((A[i][k]*w[i] for i in supp),Z)%M for k in range(n)]
            assert all(not v%G for v in row)
            out.append(primitive_row([v//G for v in row]))
        prec-=1;M=G**prec;A=[[v%M for v in row] for row in out]
        total+=n-r;iterations+=1
    print(f"{label}: exact valuation {total}, {iterations} layers.",flush=True)
    return total


def exact_degree(A,p=P0,prec=62):
    # Column shifts are only a heuristic choice of an upper degree bound.
    # Any integer shifts with the following verified row maxima suffice.
    from scipy.optimize import linear_sum_assignment
    n=len(A);D=[[a.degree() if a else -100000 for a in row] for row in A]
    I,J=linear_sum_assignment(D,maximize=True)
    c=[0]*n
    for _ in range(n):
        old=c[:]
        for i,j in zip(I,J):
            for k in range(n):c[k]=min(c[k],c[j]+D[i][j]-D[i][k])
        if c==old:break
    d=[max(D[i][j]+c[j] for j in range(n)) for i in range(n)]
    upper=sum(d)-sum(c)
    B=[[fmpz_poly([int(a[k]) if 0<=k<=a.degree() else 0
                  for k in range(d[i]-c[j],d[i]-c[j]-prec,-1)])
        for j,a in enumerate(row)] for i,row in enumerate(A)]
    return upper-local_block_valuation(B,fmpz_poly([0,1]),prec,p,0,"infinity")


def exact_local(A,g,prec,p,root,solve_field=False):
    n=len(A);d=g.degree();a=int(g.leading_coefficient())
    # z=a*x gives a monic integer local polynomial. Column scalars
    # are harmless units; all remainder arithmetic remains integral.
    G=fmpz_poly([int(g[k])*a**(d-1-k) for k in range(d)]+[1])
    deg=[max(A[i][j].degree() for i in range(n)) for j in range(n)]
    M=G**prec
    B=[[fmpz_poly([int(c)*a**(deg[j]-k) for k,c in enumerate(v)])%M
        for j,v in enumerate(row)] for row in A]
    return local_block_valuation(B,G,prec,p,a*root%p,f"local degree={d}, root={root} mod {p}",solve_field)


def check_projection(structure_only=False):
    eq,uv0,uv1,kc,kc_alt,left,four,quad=m["single_middle_curve_data"](projection=True)
    mons,guards,matrices=m["guarded_dp_multiplication"](eq,("q","r","t"),"x",46)
    # Every scalar denominator in the subsequent algebra arithmetic is
    # supported on these exact lift/division guards.
    G=fmpz_poly([1])
    for g in guards:
        assert g and nmod_poly(list(map(int,g)),P0)
        G=G*g//G.gcd(g)
    gf=[f for f,e in G.factor()[1]]
    assert {tuple(map(int,f)) for f in gf}=={tuple(f) for f in GUARDS}
    quartics=[fmpz_poly(c) for c in Q4]
    allf=gf+quartics
    print("Guarded base algebra: 46 monomials and",len(gf),"base guards.",flush=True)
    E=Algebra(mons,matrices)
    print("Exact finite-algebra multiplication table.",flush=True)
    leftE=E.det4(left)
    A,den=E.restricted_integer(leftE)
    def supported(d,g):
        assert d
        while d.degree()>0:
            a=d.gcd(g)
            if a.degree()==0:return False
            d=d//a
        return True
    assert all(supported(d,G) for d in den)
    print("Exact left-pencil multiplication matrix.",flush=True)
    A,B=normalize_matrix(A)
    P=lambda a:nmod_poly(list(map(int,a)),P0)
    D=modular_det([[P(a) for a in row] for row in A])
    assert D and exact_degree(A)==D.degree()==15150
    contents=product(B,fmpz_poly([1]))
    assert P(contents).degree()==contents.degree()
    Dfull=D*P(contents)
    common=Dfull
    # A second determinant witness whose local valuations at the two
    # quintic base guards are considerably cheaper to exhaust.
    u,v=map(E.eval,uv0)
    a,b,c=map(E.eval,quad)
    E2=E.add(E.mul(E.add(E.mul(a,v),E.mul(b,u)),v),E.mul(c,E.mul(u,u)))
    A2,den2=E.restricted_integer(E2)
    assert all(supported(d,G) for d in den2)
    A2,B2=normalize_matrix(A2)
    D2=modular_det([[P(a) for a in row] for row in A2])
    assert D2 and exact_degree(A2,prec=50)==D2.degree()==9635
    contents2=product(B2,fmpz_poly([1]))
    assert P(contents2).degree()==contents2.degree()
    common=common.gcd(D2*P(contents2))
    # Compute four further determinant images directly over F_p(x).
    # Their defining rational coefficients lift to QQ(x) with the same guards.
    R=Algebra(mons,matrices,P0)
    jobs=[("K00",R.horner_homogeneous(kc,*uv0)),
          ("K01",R.horner_homogeneous(kc,*uv1)),
          ("Kalt",R.horner_homogeneous(kc_alt,*uv0)),
          ("four-column",R.det4(four))]
    for tag,v in jobs:
        M,den=R.restricted_integer(v);M,C=normalize_matrix(M)
        d=modular_det(M)*product(C,R.o)
        assert d
        common=common.gcd(d)
        print(tag,"common modular divisor degree",common.degree(),flush=True)
    support=R.o
    for f in allf:
        assert [(g.degree(),e) for g,e in f.factor()[1]]==[(f.degree(),1)]
        fp=P(f)
        assert fp.degree()==f.degree() and support.gcd(fp).degree()==0
        support*=fp
    h=common
    while True:
        g=h.gcd(support)
        if g.degree()==0:break
        h=h//g
    assert h.degree()==0
    if structure_only:
        print("Diagnostic: modular support and exact determinant degrees verified; local valuations not replayed.",flush=True)
        return
    # Degree preservation is already checked on D_left.  Exhaust the
    # multiplicities of its reductions at every possible modular factor.
    # This prevents an unrecognized rational factor from reducing to a
    # guard or exceptional quartic.
    local_precision={ (0,1):42, (1,7):8, (-1,2):22, (14,9):11, (5,17):31,
                      (3,-44,187,-286,143):22,
                      (-3,75,-550,1650,-2145,1001):22,
                      (-28,350,-1540,3080,-2860,1001):22,
                      tuple(Q4[0]):3,tuple(Q4[1]):5,tuple(Q4[2]):7,tuple(Q4[3]):9 }
    for g in allf:
        key=tuple(map(int,g))
        if key in (tuple(GUARDS[6]),tuple(GUARDS[7])):
            mat,det,cont=A2,D2,contents2
            prec=15
        else:
            mat,det,cont=A,D,contents
            prec=local_precision.get(key,0)
        gp=P(g)
        assert gp.degree()==g.degree()
        k=valuation(det,gp)
        mods=gp.factor()[1]
        assert all(e==1 and valuation(det,h)==k for h,e in mods)
        assert valuation(P(cont),gp)==valuation(cont,g)
        assert all(valuation(P(cont),h)==valuation(cont,g) for h,e in mods)
        if not k:continue
        assert prec
        found=None
        for p in (P0,1009,1013,1019,1021,1031,1033,1039):
            z=nmod_poly(list(map(int,g)),p)
            if z.degree()!=g.degree():continue
            for h,e in z.factor()[1]:
                if h.degree()==1 and e==1:
                    found=(p,-int(h[0])*pow(int(h[1]),-1,p)%p);break
            if found:break
        assert found
        assert exact_local(mat,g,prec,*found,solve_field=(mat is A2))==k
    print("Exact projection supported on the base guards and four exceptional quartics.",flush=True)



def check_guard_fibers():
    """The base guards are not assumed nonzero at a physical clock."""
    import sympy as sp
    eq,uv0,uv1,kc,kc_alt,left,four,quad=m["single_middle_curve_data"](projection=True)
    data=[(45,1009,144),(45,1009,505),(45,1009,559),(46,1009,254),
          (45,1019,1015),(45,1009,433),(45,1009,615),
          (46,1009,810),(45,1009,890),(46,1009,965)]
    x=sp.Symbol("x")
    # x=0 itself is forbidden for the proper middle clock.
    for i,(n,p,xx) in enumerate(data,1):
        g=GUARDS[i];J=sp.Poly(sum(c*x**k for k,c in enumerate(g)),x,domain=sp.QQ)
        assert J.is_irreducible
        gp=nmod_poly(g,p)
        assert not gp(xx) and gp.degree()==J.degree() and gp.derivative()(xx)
        mons,coeffs,leads,raw=m["guarded_dp_multiplication"](
            eq,("q","r","t"),"x",n,minpoly=J.as_expr())
        def red(c):return int(c.numerator)*pow(int(c.denominator),-1,p)%p
        def at(a):return int(nmod_poly([red(c) for c in a],p)(xx))
        # No coefficient denominator from the lift or reduction may
        # vanish at the chosen simple residue.
        assert all(int(c.denominator)%p for a in coeffs for c in a)
        assert all(at(a) for a in leads)
        mats={}
        for v,entries in raw.items():
            A=[[0]*n for _ in range(n)]
            for j,k,a,b in entries:A[j][k]=at(a)*pow(at(b),-1,p)%p
            mats[v]=nmod_mat(A,p)
        one=nmod_mat([[int(i==j) for j in range(n)] for i in range(n)],p)
        zero=nmod_mat(n,n,p)
        def ev(P):
            terms={}
            for e,c in P.to_dict().items():
                terms[e[:3]]=(terms.get(e[:3],0)+red(c)*pow(xx,e[3],p))%p
            def horner(terms,j):
                if not terms:return zero
                if j==3:return one*next(iter(terms.values()))
                groups={}
                for e,c in terms.items():groups.setdefault(e[j],{})[e]=c
                out=zero
                for k in reversed(range(max(groups)+1)):
                    out=out*mats["qrt"[j]]
                    if k in groups:out=out+horner(groups[k],j+1)
                return out
            return horner(terms,0)
        if i!=6:
            U,V=map(ev,uv0);E=zero;W=one
            for c in kc:E=E*U+ev(c)*W;W=W*V
        else:
            A=[[ev(four[j][i]) for j in range(4)] for i in range(4)]
            E=zero
            for perm in permutations(range(4)):
                z=one
                for j,k in enumerate(perm):z=z*A[j][k]
                if sum(perm[j]>perm[k] for j in range(4) for k in range(j+1,4))%2:E=E-z
                else:E=E+z
        assert E.rank()==n
        print(f"Base guard {i}, degree {J.degree()}, residue ({p},{xx}): rank {n}/{n}.",flush=True)


if __name__=="__main__":
    import sys
    if "--guard-fibers-only" in sys.argv:
        check_guard_fibers()
    elif "--projection-only" in sys.argv:
        check_projection()
    elif "--projection-structure-only" in sys.argv:
        check_projection(structure_only=True)
    else:
        check_projection()
        check_guard_fibers()
        m["check_five_split_exceptional_middle_fibers"]()
        print("The zero-correction regular five-split adjacent distinct-middle inventory is excluded.")

