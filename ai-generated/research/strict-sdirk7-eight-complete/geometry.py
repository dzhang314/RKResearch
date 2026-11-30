"""Exact geometric residue audit for the finite free spectral algebra."""
from itertools import combinations
from flint import fq_default_ctx, fq_default_poly_ctx, fmpz_mod_poly_ctx, nmod_poly


ALL_DEGREES=[1,1,2,2,4,4,7,15,17,25,40,44,60,65,175,283,1012]
JOINT_DEGREES=[1,2,7,17,44,60,65,175]


class Quadratic:
    """Elements a+b*u, u^2=s*u-w. When split we only use base constants."""
    def __init__(self,E,s,w):
        self.E,self.s,self.w=E,s,w
        self.one=(E.one(),E.zero()); self.zero=(E.zero(),E.zero())

    def lift(self,a):
        return a,self.E.zero()

    def mk(self,n):
        return self.lift(self.E(n))

    def add(self,a,b):
        return a[0]+b[0],a[1]+b[1]

    def sub(self,a,b):
        return a[0]-b[0],a[1]-b[1]

    def mul(self,a,b):
        return a[0]*b[0]-self.w*a[1]*b[1],a[0]*b[1]+a[1]*b[0]+self.s*a[1]*b[1]

    def inv(self,a):
        x,y=a; q=(x*x+x*y*self.s+y*y*self.w).inverse()
        res=((x+y*self.s)*q,-y*q)
        assert self.mul(a,res)==self.one
        return res

    def div(self,a,b):
        return self.mul(a,self.inv(b))

    def eval(self,p,x):
        y=self.zero
        for a in p[::-1]:y=self.add(a,self.mul(y,x))
        return y

    def pow(self,x,j):
        y=self.one
        while j:
            if j&1:y=self.mul(x,y)
            x=self.mul(x,x); j>>=1
        return y

    def scale(self,x,j):
        return self.mul(x,self.mk(j))


def interpolate(E,s,z,reversed_bank):
    add,sub,mul,k=E.add,E.sub,E.mul,E.mk
    d=E.eval([k(-2),k(1),k(4),k(-1)],s)
    assert d!=E.zero and s!=E.zero
    h0=mul(E.pow(s,2),sub(s,E.one))
    h1=mul(mul(s,sub(s,k(2))),sub(E.one,E.scale(s,2)))
    h2=E.div(mul(sub(s,k(2)),E.pow(sub(s,E.one),2)),k(2))
    local=[add(E.one,E.scale(s,i)) for i in range(3)]
    physical=[sub(z,x) for x in local] if reversed_bank else local
    seeds=[E.div(E.scale(E.eval([h0,h1,h2],x),2),d) for x in local]
    assert E.zero not in seeds
    L3=[E.scale(E.pow(z,3),-1),E.scale(E.pow(z,2),12),E.scale(z,-30),k(20)]
    L4=[E.pow(z,4),E.scale(E.pow(z,3),-20),E.scale(E.pow(z,2),90),E.scale(z,-140),k(70)]
    out=[[E.zero]*3 for _ in range(3)]
    for i,x in enumerate(physical):
        y,t=[c for j,c in enumerate(physical) if j!=i]
        dd=E.inv(mul(sub(x,y),sub(x,t)))
        c=[mul(mul(y,t),dd),mul(sub(E.zero,add(y,t)),dd),dd]
        v=[E.div(E.eval(L3,x),seeds[i]),E.div(E.eval(L4,x),seeds[i]),seeds[i]]
        for j,d in enumerate(v):
            for q,b in enumerate(c):out[j][q]=add(out[j][q],mul(d,b))
    return out


def rank(E,rows):
    A=[row[:] for row in rows]; z=E.zero; i=0
    for j in range(len(A[0])):
        k=next((t for t in range(i,len(A)) if A[t][j]!=z),None)
        if k is None:continue
        A[k],A[i]=A[i],A[k]; a=E.inv(A[i][j]); A[i]=[E.mul(a,b) for b in A[i]]
        for t in range(i+1,len(A)):
            if A[t][j]!=z:
                q=A[t][j]; A[t]=[E.sub(b,E.mul(q,c)) for b,c in zip(A[t],A[i])]
        i+=1
    return i


def pencil_rank(E,u,v,z):
    A,B=interpolate(E,u,z,False),interpolate(E,v,z,True)
    pairs=[[(B[i][j],E.sub(E.zero,A[i][j])) for j in range(3)] for i in range(2)]
    pairs.append([(A[2][j],E.sub(E.zero,B[2][j])) for j in range(3)])
    def multiply(a,b):
        return E.mul(a[0],b[0]),E.add(E.mul(a[0],b[1]),E.mul(a[1],b[0])),E.mul(a[1],b[1])
    minors=[]
    for i,i1 in combinations(range(3),2):
        for j,j1 in combinations(range(3),2):
            a=multiply(pairs[i][j],pairs[i1][j1]); b=multiply(pairs[i][j1],pairs[i1][j])
            minors.append([E.sub(c,d) for c,d in zip(a,b)])
    assert len(minors)==9
    return rank(E,minors)


def field_coefficients(B,A,axis,z=None):
    """Evaluate S at the field's literal generator; optionally evaluate z."""
    E=B.base_field(); dims=A.degrees(); powers=[E.one()]; rows={}
    if z is not None:
        for _ in range(dims[2]):powers.append(powers[-1]*z)
    for (i,j,k),a in A.terms():
        if axis==2:assert j==0
        d=(k,0) if axis==2 else (j,k)
        rows.setdefault(d,[0]*(dims[0]+1))[i]=int(a)
    out=[E.zero() for _ in range(dims[axis]+1)]
    for (i,k),v in rows.items():out[i]+=E(v)*powers[k]
    return B(out)


def geometric_audit(prime,projected,Q,R,D,F,H):
    # All factors are checked, not just prime-field roots or selected small components.
    lc,fs=projected.factor(); assert lc!=0
    chk=nmod_poly([int(lc)],prime)
    for f,e in fs:chk*=f**e
    assert chk==projected and all(e==1 for f,e in fs)
    assert sorted(f.degree() for f,e in fs)==ALL_DEGREES
    ext=fmpz_mod_poly_ctx(prime)
    hits=[]; split_degrees=[]
    for f,e in fs:
        n=f.degree(); defining=ext([int(a) for a in f.coeffs()]); assert defining.is_irreducible()
        E=fq_default_ctx(modulus=defining,fq_type='FQ_NMOD',check_modulus=False)
        S=E.gen(); B=fq_default_poly_ctx(E)
        a,b=[field_coefficients(B,P,2) for P in (F,H)]
        assert a.degree()==30 and b.degree()==92
        g=a.gcd(b); assert g.degree()==1 and g[1].is_one()
        Z=-g[0]
        p1,p2,p3=[field_coefficients(B,P,1,Z) for P in (Q,R,D)]
        h=p1.gcd(p2).gcd(p3)
        if h.is_one():continue
        assert h.degree()==1 and h[1].is_one() and not Z.is_zero()
        W=-h[0]; disc=S*S-4*W; assert not disc.is_zero()
        L=Quadratic(E,S,W)
        if disc.is_square():
            t=disc.sqrt(); u,v=L.lift((S+t)/2),L.lift((S-t)/2)
            split_degrees.append(n)
        else:
            u,v=(E.zero(),E.one()),(S,-E.one())
        assert L.add(u,v)==L.lift(S) and L.mul(u,v)==L.lift(W)
        assert pencil_rank(L,u,v,L.lift(Z))==3 and pencil_rank(L,v,u,L.lift(Z))==3
        hits.append(n)
    assert sorted(hits)==JOINT_DEGREES
    print('F101 exact degree 1818; degree-1757 quotient factors:',ALL_DEGREES,flush=True)
    print('joint fields:',JOINT_DEGREES,'all both-orientation pencil ranks=3; split spacing fields:',sorted(split_degrees),flush=True)
