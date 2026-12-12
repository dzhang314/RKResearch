#!/usr/bin/env python3
"""Unrun CRT forms and separately gated projective screen."""

import ast
import json
from hashlib import sha256
from math import comb
from os import environ, pathsep
from pathlib import Path
from sys import argv

from flint import nmod_poly

P=19
ONE=nmod_poly([1],P)
ZERO=nmod_poly([],P)
TPAR=nmod_poly([0,1],P)
A_PHASE="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-crt-ingress-a-receipt"
WEIGHTED="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-weighted-coordinate-reconstruction-receipt"
NORM="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-structural-division"
JAC="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-comparison-norm"
TWO="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-two-cubic-resultant-p19-preflight"
FIFTH="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-cubic-residue-p19-pilot"
QUINTIC="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-single-degree-five-fifth"
PINS={
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-comparison-norm": "b0f149426965e78bd56daa3d39c60937237b21c5a8ff8a37fbe5db6c00f361c5",
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-cubic-residue-p19-pilot": "0822a5d028edab2b61b6c90a6b020fc99cdfd4dd5d2d7e497113aee9748aee3d",
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-crt-ingress-a-receipt": "87b7535c1fe9eb808b2111ca2f97e6deaa44401198da4d2c9639c6d2d5aecd40",
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-single-degree-five-fifth": "fe92bbe9b63ce12c2b1ae959a43844c7878608c86d6837382c231be123656ea4",
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-structural-division": "df0e84da9c6a6e03b70341f1a458eb0796fc92d81b97ef5201a1cbb7bfcd4485",
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-weighted-coordinate-reconstruction-receipt": "7f5958a47b1e738ebd9bd252e3f403ca41137a2f9219e999b2831ce65541ea37",
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-two-cubic-resultant-p19-preflight": "b680a708842d4b69bc318cc3ee53c4a0b324ded71c5328eb453ec55418376beb"
}
A_STDOUT="3c5090ede3e0983ecd5a0122955c44794c4889e90f07e29e741f3984e02e4f26"
A_SHA="109bcb4238d0540eb33ec2c2e71ae1fa05c6762816ff96ca2a15ad34161b406a"
A_COEFFICIENTS=["38d4eb5c8f887ca234c4c5b63785666bb878a8f7e21f8176e19e34b98db72e7e","e4e27266672ff61312609807999dd874a42521fb9577671be6e36dc60472febc","cf54f6b6baac475c048d116eabbb2340d9ade9bcdae27a3a670b547595e1cd41","18655dd405e066371a4913496ec81e6f0da87ee2875fc3ec10e6917e2fa8c860","6fa4ecee26e76371c29d912e0cc7eacaed71f903cdfc2597878b03551bf0158a"]
BANK_SHA="06f8352b07688ee27507f257d64ddd3b0ba7fcf47aace3d2d362ca1231436c68"
MODULUS_SHA="38d4eb5c8f887ca234c4c5b63785666bb878a8f7e21f8176e19e34b98db72e7e"
COMPLEMENT_SHA="96f618a087bf7da0a92b8cf24989e5556b76a205a48f090be4a405aff245bd49"
NORM_STDOUT="6fa4f99abf84b3d2e4361b283dbb3f90f01560215abb8dfba24e65e97b67667a"
NORM_COEFF="823ab35700a7576bcf06a1a592d205d6461345856f8017750a0bd45d87059628"
NORM_MONIC="77e706520a93a229a267d4202301bf811c579db7e86633954220388251fc9e9d"
JAC_SRC="a936c5e6a84413405bb92cb93da4ca597590d2d445654a6d62586eabf9c930ef"
PAIR_SRC="d7e02d696b8a17eb26338cc27cffc865956f9cf0615e15de053a0ed97ca61bc0"
FIFTH_SRC="fa3d1f8d4392cb5a383f03fb3fe25931118da55aac2e2ed2e19989e57efcb6d1"
Q5_STDOUT="25917ad99df6f913d3e09b51d9c056f2c694417f928af0e8ced5a77964e6750b"
MAX_B_PRODUCTS=50000


def sha(x):
    return sha256(x).hexdigest()


def jtext(o):
    return json.dumps(o,ensure_ascii=True,separators=(",",":"))


def hs(o):
    return sha(jtext(o).encode("ascii"))


def co(p):
    return [int(p[i]) for i in range(p.degree()+1)]


def get_line(lines,prefix):
    r,=[line[len(prefix):] for line in lines if line.startswith(prefix)]
    return json.loads(r)


def fail(label,factor=None,detail=None):
    o={"step":label}
    if factor is not None:
        o["factor_degree"]=factor.degree()
        o["factor_coefficients"]=co(factor)
    if detail is not None:
        o["detail"]=detail
    print("CRT phase-B diagnostic "+jtext(o),flush=True)
    raise AssertionError(label)


def require(ok,label,detail=None):
    if not ok:
        fail(label,detail=detail)


def snippets(folder,name,expected,defs):
    src=(folder/name).read_bytes()
    assert sha(src)==expected
    nodes=[n for n in ast.parse(src).body if isinstance(n,ast.FunctionDef) and n.name in defs]
    assert len(nodes)==len(defs) and {n.name for n in nodes}==set(defs)
    scope={"P":P,"comb":comb}
    exec(compile(ast.Module(body=nodes,type_ignores=[]),str(folder/name),"exec"),scope)
    return scope


def load_inputs():
    own=Path(__file__).resolve().parent
    lines=(own/"PINNED.tsv").read_text().splitlines()
    assert len(lines)==len(PINS)+1 and lines[0]=="packet\tmanifest_sha256"
    assert dict(r.split("\t") for r in lines[1:])==PINS
    bases=tuple(Path(s).resolve() for s in
                environ.get("RK_M5_INPUT_ROOTS",str(own.parent)).split(pathsep))
    folders={name:next(p/name for p in bases if (p/name/"SHA256SUMS").is_file()
                        and sha((p/name/"SHA256SUMS").read_bytes())==pin)
             for name,pin in PINS.items()}
    aa=folders[A_PHASE]
    names=("stdout-head.txt","G.stdout","r.stdout","u.stdout","sigma.stdout","pi.stdout","stdout-tail.txt")
    s=b"".join((aa/n).read_bytes() for n in names)
    assert len(s)==61889 and sha(s)==A_STDOUT and (aa/"expected.stderr").read_bytes()==b""
    ls=s.decode("ascii").splitlines()
    a=get_line(ls,"exact phase-A bank ")
    mod=get_line(ls,"CRT ingress modulus ")
    assert a==json.loads((aa/"BANK.json").read_bytes()) and mod==json.loads((aa/"MODULUS.json").read_bytes())
    assert a["weighted_bank_sha256"]==BANK_SHA and a["phase_A_sha256"]==A_SHA
    assert a["simple_good_degree"]==4788 and a["retained_complement_degree"]==1572
    assert a["coordinate_sha256"]==A_COEFFICIENTS and a["retained_complement_sha256"]==COMPLEMENT_SHA
    assert mod=={"degree":4788,"sha256":MODULUS_SHA,"retained_complement_degree":1572,
                 "retained_complement_sha256":COMPLEMENT_SHA}
    coords=[]
    for i,line in enumerate(ls[6:11]):
        assert line.startswith("coordinate ")
        c=json.loads(line[11:])
        assert line=="coordinate "+jtext(c) and c["name"]==("G","r","u","sigma","pi")[i]
        v=c["coefficients"]
        assert len(v)==c["degree"]+1 and all(type(x) is int and 0<=x<P for x in v)
        assert 0<=c["degree"]<=(4788 if i==0 else 4787) and v[-1]!=0
        assert hs(v)==A_COEFFICIENTS[i]
        coords.append(c)
    assert hs(coords)==A_SHA
    weighted=json.loads((folders[WEIGHTED]/"BANK.json").read_bytes())
    assert weighted["bank_sha256"]==BANK_SHA
    G,r,u,sigma,pi=[nmod_poly(c["coefficients"],P) for c in coords]
    assert G.degree()==4788 and G.leading_coefficient()==1 and G.gcd(G.derivative())==ONE
    assert hs(co(G))==MODULUS_SHA
    sb=(folders[NORM]/"expected.txt").read_bytes()
    assert sha(sb)==NORM_STDOUT
    ls=sb.decode("ascii").splitlines()
    nc=get_line(ls,"coefficients ")
    assert hs(nc)==NORM_COEFF and len(nc)==6361 and nc[-1]==18
    assert all(type(v) is int and 0<=v<P for v in nc)
    monic=[x*pow(18,-1,P)%P for x in nc]
    assert hs(monic)==NORM_MONIC
    n=nmod_poly(monic,P)
    other,rem=divmod(n,G)
    assert rem==ZERO and other.degree()==1572 and hs(co(other))==COMPLEMENT_SHA
    assert G.gcd(other)==ONE
    c0,disc=(nmod_poly(get_line(ls,s),P) for s in ("C0 coefficients ","monic-hull discriminant coefficients "))
    assert G.gcd(c0*disc)==ONE
    q=(folders[QUINTIC]/"expected.txt").read_bytes()
    assert sha(q)==Q5_STDOUT
    qq=get_line(q.decode("ascii").splitlines(),"one simple-good degree-five factor ")
    assert qq==[4,13,10,1,11,1]
    f5=nmod_poly(qq,P)
    assert G%f5==ZERO
    j=snippets(folders[JAC],"replay.py",JAC_SRC,("legendre","jacobi"))
    j7,j6=j["jacobi"](7),j["jacobi"](6)
    assert (len(j7),len(j6),j7[-1],j6[-1],j7[0],j6[0])==(8,7,6435,1716,-8,7)
    pair=snippets(folders[TWO],"preflight.py",PAIR_SRC,("integrate","multiplied","homogeneous"))
    names=("product_polys","primitive","cleared_omegas","companion_polynomial","standard_fifth")
    basic=snippets(folders[FIFTH],"pilot.py",FIFTH_SRC,names)
    ordinary=snippets(folders[FIFTH],"pilot.py",FIFTH_SRC,names)
    ordinary["cleared_omegas"]=ordinary_omegas
    return G,r,u,sigma,pi,n,other,f5,c0,j7,j6,a,pair,basic,ordinary


class Quadratic:
    """Free A[Y]/(Y^2 - sigma Y + pi), A = F19[T]/G."""
    def __init__(self,G,sigma,pi):
        self.G=G
        self.sigma=sigma
        self.pi=pi
        self.products=0
        self.inversions=0

    def raw(self,a,b):
        return QElem(self,a,b)

    def q(self,x):
        if isinstance(x,QElem):
            assert self is x.R
            return x
        if isinstance(x,int):
            return self.raw(nmod_poly([x%P],P),ZERO)
        assert isinstance(x,nmod_poly)
        return self.raw(x%self.G,ZERO)

    def mul(self,a,b):
        self.products+=1
        assert self.products<=MAX_B_PRODUCTS
        G=self.G
        if not a.b and not b.b:
            return self.raw(a.a*b.a%G,ZERO)
        if not a.b:
            return self.raw(a.a*b.a%G,a.a*b.b%G)
        if not b.b:
            return self.raw(a.a*b.a%G,a.b*b.a%G)
        t=a.b*b.b%G
        return self.raw((a.a*b.a-t*self.pi)%G,
                        (a.a*b.b+a.b*b.a+t*self.sigma)%G)

    def inverse(self,x,label):
        z=self.q(x)
        if z==1:
            return z
        self.inversions+=1
        assert self.inversions<=8
        G=self.G
        c=self.raw((z.a+self.sigma*z.b)%G,-z.b)
        product=z*c
        require(not product.b,"quadratic norm descent",label)
        g,s,t=product.a.xgcd(G)
        if g.degree()!=0:
            fail("quadratic norm is not a unit",factor=g,detail=label)
        m=pow(int(g[0]),-1,P)
        require((s*product.a+t*G)*m==ONE,"quadratic norm Bezout identity",label)
        inv=c*self.q(s*m%G)
        require(z*inv==1,"quadratic inverse identity",label)
        return inv


class QElem:
    def __init__(self,R,a,b):
        self.R=R;self.a=a;self.b=b

    def __bool__(self):
        return bool(self.a) or bool(self.b)

    def __eq__(self,y):
        if not isinstance(y,(int,nmod_poly,QElem)):
            return NotImplemented
        y=self.R.q(y)
        return self.a==y.a and self.b==y.b

    def __neg__(self):
        return self.R.raw(-self.a,-self.b)

    def __add__(self,y):
        if not isinstance(y,(int,nmod_poly,QElem)):
            return NotImplemented
        y=self.R.q(y)
        return self.R.raw(self.a+y.a,self.b+y.b)

    __radd__=__add__

    def __sub__(self,y):
        if not isinstance(y,(int,nmod_poly,QElem)):
            return NotImplemented
        y=self.R.q(y)
        return self.R.raw(self.a-y.a,self.b-y.b)

    def __rsub__(self,y):
        if not isinstance(y,(int,nmod_poly,QElem)):
            return NotImplemented
        return self.R.q(y)-self

    def __mul__(self,y):
        if not isinstance(y,(int,nmod_poly,QElem)):
            return NotImplemented
        if isinstance(y,int):
            return self.R.raw(self.a*(y%P),self.b*(y%P))
        return self.R.mul(self,self.R.q(y))

    __rmul__=__mul__

    def __rtruediv__(self,x):
        # The pinned fifth helper only asks for 1/W[7] here, and
        # this W has already been normalized to monic.
        require(self==1 and isinstance(x,int),"unexpected hidden coefficient inverse")
        return self.R.q(x)

    def __pow__(self,d):
        assert type(d) is int and 0<=d<=20
        out=self.R.q(1)
        b=self
        while d:
            if d&1:
                out=out*b
            d//=2
            if d:
                b=b*b
        return out


class PolyContext:
    def __init__(self,Q):
        self.Q=Q

    def __call__(self,a):
        if isinstance(a,QPoly):
            assert a.R is self
            return a
        return QPoly(self,[self.Q.q(t) for t in a] if isinstance(a,(list,tuple)) else [self.Q.q(a)])

    def gen(self):
        return self([0,1])


class QPoly:
    """Small clock/diagonal polynomial with monic division only."""
    def __init__(self,R,a):
        assert len(a)<=25 and all(isinstance(t,QElem) and t.R is R.Q for t in a)
        self.R=R
        n=len(a)
        while n and not a[n-1]:
            n-=1
        self.c=tuple(a[:n])

    def degree(self):
        return len(self.c)-1

    def is_zero(self):
        return not self.c

    def __getitem__(self,i):
        assert type(i) is int and i>=0
        return self.c[i] if i<len(self.c) else self.R.Q.q(0)

    def __eq__(self,y):
        if not isinstance(y,(QPoly,QElem,int,nmod_poly)):
            return NotImplemented
        return self.c==self.R(y).c

    def __neg__(self):
        return QPoly(self.R,[-c for c in self.c])

    def __add__(self,y):
        y=self.R(y)
        return QPoly(self.R,[self[i]+y[i] for i in range(max(len(self.c),len(y.c)))])

    __radd__=__add__

    def __sub__(self,y):
        return self+-self.R(y)

    def __rsub__(self,y):
        return self.R(y)+-self

    def __mul__(self,y):
        R=self.R;y=R(y)
        if not self.c or not y.c:
            return R([0])
        c=[R.Q.q(0)]*(len(self.c)+len(y.c)-1)
        for i,a in enumerate(self.c):
            if not a:
                continue
            for j,b in enumerate(y.c):
                if b:
                    c[i+j]=c[i+j]+a*b
        return QPoly(R,c)

    __rmul__=__mul__

    def __pow__(self,d):
        assert type(d) is int and 0<=d<=10
        t=self.R([1])
        for _ in range(d):
            t=t*self
        return t

    def __divmod__(self,den):
        R=self.R;b=R(den); d=b.degree()
        require(d>=0 and b[d]==1,"nonmonic clock polynomial division")
        if self.degree()<d:
            return R([0]),self
        work=list(self.c)
        q=[R.Q.q(0)]*(len(work)-d)
        for k in range(len(q)-1,-1,-1):
            z=work[k+d]
            q[k]=z
            if z:
                for j,y in enumerate(b.c):
                    work[k+j]=work[k+j]-z*y
            assert not work[k+d]
        return QPoly(R,q), QPoly(R,work[:d])

    def __mod__(self,y):
        return divmod(self,self.R(y))[1]

    def __call__(self,x):
        X=self.R.Q.q(x)
        a=self.R.Q.q(0)
        for q in reversed(self.c):
            a=a*X+q
        return a


def ordinary_omegas(R,early,r,direct):
    # Exact ordinary Hermite coefficients from the un-cleared
    # weight formula, independently of the printed cleared cardinal.
    assert not direct
    pairs=[]
    for i,s in enumerate(early):
        a,b=(e for k,e in enumerate(early) if i!=k)
        pr=(r-a)*(r-b)
        E=2*pr+2*r*((r-a)+(r-b))
        tp=(s-a)*(s-b)
        td=2*((s-a)+(s-b))
        L=(3*s-2*r)*tp-s*(r-s)*td
        B=2*tp+s*td
        unit=R.Q.inverse(s**3*tp**3,("ordinary Hermite denominator",i))
        h0=r*pr
        pairs.append((unit*h0*h0*L,unit*h0*(h0*B-E*L)))
    return pairs


def coefficients_in_A(p,label):
    ans=[]
    for j,c in enumerate(p.c):
        if c.b:
            fail("quadratic descent failed",detail={"form":label,"index":j,
                 "odd_coefficient_sha256":hs(co(c.b))})
        ans.append(c.a)
    return ans


def quartet_forms(inputs):
    G,r,u,sigma,pi,_,_,_,c0,j7,j6,a,eng,basic,ordinary=inputs
    Q=Quadratic(G,sigma,pi)
    R=PolyContext(Q)
    x=R.gen()
    a0=Q.raw(ZERO,ONE)
    b0=Q.q(sigma)-a0
    ru=Q.q(r)
    uu=Q.q(u)
    reported=a["quartic_coefficient_sha256"]
    early=(a0,b0,uu)
    lam=pow(j7[-1],-1,P)
    W=R([nmod_poly([j7[i],j6[i]],P)*lam for i in range(7)]+[1])
    P4=(x-ru)*(x-uu)*(x-a0)*(x-b0)
    require(P4.degree()==4 and P4[4]==1 and [hs(co(t)) for t in coefficients_in_A(P4,"role quartic")]==reported,
            "phase-A quartic hash")
    comp,rem=divmod(W,P4)
    require(rem.is_zero() and comp.degree()==3 and comp[3]==1 and comp*P4==W,
            "phase-A complement recombination")
    require([hs(co(z)) for z in coefficients_in_A(comp,"complement")]==a["complement_coefficient_sha256"],
            "phase-A complement hash")
    require(W[0]==Q.q(-c0) and all(W(s)==0 for s in (ru,*early)),
            "phase-A root reproduction")
    M,F,_=eng["homogeneous"](R,early,ru)
    V=x*R(j6)
    Kc=basic["standard_fifth"](R,W,early,ru,V)
    scalar=(a0*b0*uu*(a0-b0)*(a0-uu)*(b0-uu))**9
    K=Kc*Q.inverse(scalar,"cubed Hermite clearing scalar")
    alt=ordinary["standard_fifth"](R,W,early,ru,V)
    require(K==alt,"ordinary / unscaled cleared fifth determinant equality")
    forms=[]
    for name,g in (("M",M),("F",F),("K",K)):
        require(g.degree()<=3,"homogeneous degree cap",name)
        arr=coefficients_in_A(g,name)
        forms.append(arr+[ZERO]*(4-len(arr)))
    rows=[{"name":name,"degree_padding":3,"coefficients":[co(x) for x in v]}
          for name,v in zip(("M","F","K"),forms)]
    fhash=hs(rows)
    print("descent forms "+jtext({
        "phase_A_sha256":A_SHA,"forms_sha256":fhash,
        "individual_sha256":[hs(z["coefficients"]) for z in rows],
        "form_degrees":[max((i for i,x in enumerate(v) if x),default=-1) for v in forms],
        "quadratic_products":Q.products,"quadratic_norm_inversions":Q.inversions,
    }),flush=True)
    return forms,fhash


def matrix_mul(L,R,G):
    out=[]
    for row in L:
        v=[]
        for col in zip(*R):
            s=ZERO
            for a,b in zip(row,col):
                if a and b:
                    s=s+a*b
            v.append(s%G)
        out.append(v)
    return out


def adjugate6(L,G):
    B=[[ONE if i==j else ZERO for j in range(6)] for i in range(6)]
    adj=None
    for k in range(1,7):
        D=matrix_mul(L,B,G)
        tr=sum((D[i][i] for i in range(6)),ZERO)
        c=tr*(-pow(k,-1,P))
        B=[[D[i][j]+(c if i==j else ZERO) for j in range(6)] for i in range(6)]
        if k==5:
            adj=[[-z for z in row] for row in B]
    assert adj is not None
    require(all(not t for row in B for t in row),"characteristic recurrence final zero")
    target=[[c if i==j else ZERO for j in range(6)] for i in range(6)]
    require(matrix_mul(L,adj,G)==target and matrix_mul(adj,L,G)==target,"two-sided adjugate identity")
    return c,adj


def columns(p):
    return [[ZERO]*j+p+[ZERO]*(2-j) for j in range(3)]


def projective(inputs,forms):
    G,_,_,_,_,n,other,f5,*_=inputs
    M,F,K=forms
    L=[list(row) for row in zip(*(columns(M)+columns(F)))]
    K5=[list(row) for row in zip(*columns(K))]
    require(len(L)==6 and all(len(z)==6 for z in L),"binary cubic Sylvester orientation")
    require(len(K5)==6 and all(len(z)==3 for z in K5),"binary cubic fifth column orientation")
    det,adj=adjugate6(L,G)
    if det:
        fail("pair determinant did not vanish on full modulus",factor=G.gcd(det),
             detail={"determinant_sha256":hs(co(det))})
    rk=G
    for row in adj:
        for z in row:
            rk=rk.gcd(z)
    if rk!=ONE:
        fail("pair rank drops below five; do not discard components",factor=rk)
    C=matrix_mul(adj,K5,G)
    survivors=G
    for row in C:
        for z in row:
            survivors=survivors.gcd(z)
    require(survivors==ONE or survivors.leading_coefficient()==1,"survivor gcd monicity")
    require(G%survivors==ZERO and all(z%survivors==ZERO for row in C for z in row),
            "survivor exact divisibility")
    smoke=survivors.gcd(f5)
    if smoke!=ONE:
        fail("contradicts verified individual quintic companion",factor=smoke)
    eliminated,rem=divmod(G,survivors)
    require(rem==ZERO and eliminated*survivors==G and eliminated.gcd(survivors)==ONE,
            "exact simple-good survivor complement")
    retained=other*survivors
    require(retained*eliminated==n,"retain all non-simple-good components")
    print("projective rank "+jtext({
        "pair_determinant_zero":True,"rank_five_all_components":True,
        "fifth_columns_checked":18,"quintic_control_passed":True,
        "adjugate_sha256":hs([[co(z) for z in row] for row in adj]),
        "test_entries_sha256":hs([[co(z) for z in row] for row in C]),
    }))
    print("simple-good survivor "+jtext({
        "degree":survivors.degree(),"sha256":hs(co(survivors)),"coefficients":co(survivors),
        "eliminated_degree":eliminated.degree(),
        "untouched_complement_degree":other.degree(),"untouched_complement_sha256":hs(co(other)),
        "full_retained_degree":retained.degree(),"full_retained_sha256":hs(co(retained)),
    }))
    print("Only the simple-good components were screened, with finite and infinite diagonal points.")
    print("No lifting, no exclusion of the untouched complement, and no unrestricted stage-bound claim.")


def main():
    opts=argv[1:]
    require(opts==["forms"] or (len(opts)==2 and opts[0]=="screen" and len(opts[1])==64
            and all(c in "0123456789abcdef" for c in opts[1])),
            "separate forms or screen gate")
    I=load_inputs()
    forms,hash_=quartet_forms(I)
    if opts[0]=="forms":
        print("Forms and descent only. No projective rank or parameter exclusion run.")
    else:
        require(hash_==opts[1],"separately approved forms digest mismatch")
        projective(I,forms)


if __name__=="__main__":
    main()
