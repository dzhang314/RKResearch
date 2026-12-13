"""Four fixed midpoint factors: actual lower profile, trace, and unordered match rank."""
import ast
from hashlib import sha256
from itertools import combinations
import json
import os
from pathlib import Path
import re
import resource
import sys

PINS = {
  "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-literal-midpoint-exact-r-support-phase-one-selector": {
    "SHA256SUMS": "8257076daa84184a93ae842c13cdc06d682f27ef427c1d1fc86c3b18925ee211",
    "replay.py": "61f30461c8f7186f4ce7f06a2b6fa9e18c444aa49367f7eb5d5f9f20e1f3956d",
    "receipt.txt": "e0b1156a20ad54ab38d5b0ee8d24672936567f7400aa69f2a432d4699b326e85",
    "RESULT.sha256": "7ecbd5252f04ddc9c2a52c0b8c6b8f2300bbdf1e8c74d935824b9a9e77d1752f"
  },
  "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-literal-midpoint-trace-zero-phase-two-selector": {
    "SHA256SUMS": "2831ffa8022d73f9ab6dc4a11c0606c53a629df5343a2e9284ecd9b225e89035",
    "receipt.txt": "c5881e60c41ee71009a901f66ff43159156ee77a326b589cd5b8c7c1b0524820",
    "RESULT.sha256": "fc6b887b7e191343df4f2436f109f91c49fb57993cf5ae1e046ea3aecdc3c4ad"
  },
  "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-symmetric-regular-f-projection": {
    "SHA256SUMS": "119adf2f561c9b4b84dd8f04d3d5bcd20b064dcd337bbe7a98138b16cc4a22e2",
    "README.md": "7f4f0962cc933854c33c2928b1bb8e240610ce47eb95d46f4a1a2151c68e7c19",
    "replay.py": "6be3890b982ef39813c6f85e7f6ba8f46c616016dcca4d04a91f224262ed4791"
  },
  "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-unordered-root-pair-projection": {
    "SHA256SUMS": "42204309c8cc440c22e11d2ef96870bf5d87c4316f12f905987295569dba07c0",
    "README.md": "57a89d400f0e49717ed1ce9b0c51592b3193dfe0df4cab3267c1a17c54c7ba5a",
    "replay.py": "637663569187e16710d8a782bccb34d9bcc57071f17375bee30ff7cb668148c7"
  },
  "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-literal-thirteen-quadratic-reverse-trace": {
    "SHA256SUMS": "05095047d0f0e84f85a37522fe70f3cfbf72eed953de1649194ecfba251d40c6",
    "README.md": "fb3b86841979355402da679011ac0f8b61ce348f504316abb0dc1e00656a5fb5"
  }
}
PHASE = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-literal-midpoint-exact-r-support-phase-one-selector"
ZERO = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-literal-midpoint-trace-zero-phase-two-selector"
CHART = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-symmetric-regular-f-projection"
PRIME=61

class Open(Exception):
    pass

def need(x,s):
    if not x:
        raise Open(s)

def authenticate():
    base=Path(__file__).resolve().parent.parent
    D={}
    for slug,files in PINS.items():
        D[slug]={}
        for name,sha in files.items():
            p=base/slug/name
            s=p.read_bytes()
            assert sha256(s).hexdigest()==sha
            D[slug][name]=(p,s.decode("utf-8"))
    return D

def inverse(a,b):
    q,r=a%b,b
    u,v=b.ring.one,b.ring.zero
    while r:
        d,m=divmod(q,r)
        q,r=r,m
        u,v=v,u-d*v
    need(q.degree()==0,"nonunit original polynomial inverse")
    return (u/q[0,])%b

def compose(f,g):
    z=g.ring.zero
    for i in range(f.degree(),-1,-1):
        z=z*g+f.get((i,),f.ring.domain.zero)
    return z

def rank_push(basis,v,one,zero):
    v=list(v)
    for j in range(len(v)):
        q=v[j]
        if q==zero:
            continue
        if j in basis:
            v=[x-q*y for x,y in zip(v,basis[j])]
        else:
            a=one/q
            basis[j]=[a*x for x in v]
            return

def pair_ops(U,K):
    one,zero=K.one,K.zero
    C=[[zero for j in range(4)] for i in range(4)]
    for i in range(3):
        C[i+1][i]=one
    for i in range(4):
        C[i][3]=-U.get((i,),zero)
    pairs=list(combinations(range(4),2))
    S,M=[],[]
    def d(i,j):
        return one if i==j else zero
    for a,b in pairs:
        S.append([C[a][i]*d(b,j)+d(a,i)*C[b][j]-C[b][i]*d(a,j)-d(b,i)*C[a][j]
                  for i,j in pairs])
        M.append([C[a][i]*C[b][j]-C[a][j]*C[b][i] for i,j in pairs])
    assert all(sum((S[i][k]*M[k][j]-M[i][k]*S[k][j] for k in range(6)),zero)==zero
               for i in range(6) for j in range(6))
    return S,M

def remaining_rank(gates,S,M,K,y,e=None):
    one,zero=K.one,K.zero
    basis={}
    n=1 if e is None else e.degree()
    target=6*n
    # Keep every coefficient in the declared polynomial ring on the finite leg.
    if e is not None:
        Y=y.ring
        def lifted(q):
            return Y.from_dict({(0,):q}) if q!=zero else Y.zero
        Sop=[[lifted(q) for q in row] for row in S]
        Mop=[[lifted(q) for q in row] for row in M]
        diag_zero=Y.zero
    else:
        Sop,Mop,diag_zero=S,M,zero
    def cf(p,i):
        return p.get((i,),zero)
    for g,(a,b,c) in enumerate(gates):
        if e is None:
            a,b,c=(cf(q,4) for q in (a,b,c)) # fixed projective infinity
        else:
            a,b,c=(q%e for q in (a,b,c))
        for j in range(6):
            col=[(a if i==j else diag_zero)+b*Sop[i][j]+c*Mop[i][j] for i in range(6)]
            if e is None:
                rank_push(basis,col,one,zero)
            else:
                col=[q%e for q in col]
                for j0 in range(n):
                    v=[cf(q,i) for q in col for i in range(n)]
                    rank_push(basis,v,one,zero)
                    if j0+1<n:
                        col=[(q*y)%e for q in col]
            if len(basis)==target:
                return [len(basis),target,g+1]
    return [len(basis),target,len(gates)]

def field_check(data,env,raw,co,fc):
    Qc=env["Poly"].from_dict({(i,):int(a) for i,a in enumerate(fc)},
                             (env["symbols"]("rbar"),),domain=env["GF"](PRIME))
    K=env["Ext"](Qc)
    one,zero=K.one,K.zero
    r=K.generator
    def ev(c):
        z=zero
        for a in reversed(c):
            z=z*r+K(int(a)%PRIME)
        return z
    def rf(v):
        d=ev(co(v.d))
        need(d!=zero,"original scalar denominator nonunit")
        return ev(co(v.n))/d
    assert ev(fc)==zero
    t=one/2
    j0,j1=(rf(raw["sqrs"][0][i]) for i in (0,1))
    need(j1!=zero,"original affine tenth leader not a unit")
    xt=-j0/j1
    try:
        A=env["Chart"](K,t,r,xt)
    except (AssertionError,ZeroDivisionError) as err:
        raise Open("original Chart lower Cramer/old-row guards unpaid") from err
    x,R=A.x,A.R
    H,I,P,U=A.H11,A.D11,A.P,A.U
    def ppx(q):
        return R.from_dict({(i,):rf(q[i]) for i in range(q.degree()+1)})
    need((A.P,A.m,A.Q,A.T,A.Rr,A.qq)==tuple(ppx(raw[q]) for q in ("P","m","Q","T","rr","qq")),
         "literal normalized old formulas mismatched")
    d,g=ppx(raw["Dg"]),ppx(raw["Hg"])
    need(d(xt)!=zero and d(xt)*A.v10==g(xt),"actual tenth original head pivot/identity")
    old=A.old11
    gcd=env["pgcd"]
    need(H.degree()==5 and I.degree()==2 and gcd(H,I).degree()==0 and
         U.degree()==4 and U[4,]==one and gcd(I,old).degree()==0,
         "true H/I degree, old singleton pivot or monic U lost")
    need(gcd(old,old.diff(x)*x*(x-2)).degree()==0,
         "original old singletons or filled clock coalesced")
    assert H(one)==I(one) and (H-A.f(x)*I)%A.Q==0
    assert (H-A.VT*I)%A.T==0 and H(xt)==I(xt)*A.v10
    Theta=(x-1/t)*A.phi(x)
    need(P.degree()==5 and P(one)==zero and A.m(one)==zero and
         gcd(P,(x-2)*Theta).degree()==0,
         "original literal midpoint and fixed quintic inverses unpaid")
    # Direct normalized trace, evaluated without choosing a clock.
    Y,y=env["ring"]("rho",K)
    Z=R.gens[0]
    D=(132*Z**5-330*Z**4+300*Z**3-120*Z*Z+20*Z-1)/132
    Psi=compose(A.phi(x),Z/t)
    need(compose(P,Z/t).monic()==D and gcd(Psi,D).degree()==0,
         "fixed physical midpoint quotient not paid")
    physH=compose(H,Z/t)
    classz=((1-Z)**3*physH*inverse(Psi,D))%D
    s=compose(classz,1-Z)
    v=[s.get((j,),zero) for j in range(5)]
    e0=(v[2]+K(5)*v[3]/2+K(175)*v[4]/44)/20
    e1=-(v[3]+K(5)*v[4]/2)/8
    e2=v[4]/12
    E=Y.from_dict({(i,):c for i,c in enumerate((e0,e1,e2)) if c!=zero})
    need(E!=0,"unexpected identically-zero normalized trace; no gate inference")
    if E.degree()>0:
        div=gcd(E,E.diff(y))
        finite,rem=divmod(E,div)
        assert rem==0
        finite=finite.monic()
    else:
        finite=None

    # C6* depends affinely on the true unordered Q2 coefficients.
    invH=inverse(H,I)
    CC=[]
    for q in (x*x,-x,R.one):
        z=old*q
        a1=z*invH%I
        c,rem=divmod(z-H*a1,I)
        assert rem==0 and c.degree()<=6 and H*a1+I*c==z
        CC.append(c%P)
    HH=[-H%P,-(x*H)%P]
    Z0=Theta*inverse(x-2,P)%P
    xx=(1-y)/t
    def rho_constant(c):
        return Y.from_dict({(0,):c}) if c!=zero else Y.zero
    B=[Y.zero for i in range(5)]
    for j in range(5):
        z=(Z0*x**j)%P
        sc=sum((xx**(k-1-j)*rho_constant(P.get((k,),zero)) for k in range(j+1,6)),Y.zero)
        B=[v-sc*rho_constant(z.get((i,),zero)) for i,v in enumerate(B)]
    assert all(v.degree()<=4 for v in B)
    gates=[]
    for J in combinations(range(5),4):
        gs=[]
        for c in CC:
            W=[[u.get((i,),zero) for u in (c,*HH)] for i in J]
            p=Y.zero
            for i,j in enumerate(J):
                sub=[row for n,row in enumerate(W) if n!=i]
                p+=B[j]*rho_constant((-1)**(i+3)*env["det"](sub,one))
            gs.append(p)
        gates.append(gs)
    S,M=pair_ops(U,K)
    out={}
    if finite is not None:
        out["finite"]=remaining_rank(gates,S,M,K,y,finite)
    if e2==zero:
        out["infinity"]=remaining_rank(gates,S,M,K,y)
    assert out
    return E.degree(),out

def main():
    resource.setrlimit(resource.RLIMIT_CPU,(48,52))
    resource.setrlimit(resource.RLIMIT_AS,(1024*1024**2,1024*1024**2))
    data=authenticate()
    psrc=data[PHASE]["replay.py"]
    rec=json.loads(data[PHASE]["receipt.txt"][1].splitlines()[0])
    assert rec["exact t"]==[1,2] and rec["prime"]==PRIME
    assert rec["canonical F specialization equality asserted"] is False
    ztext=data[ZERO]["receipt.txt"][1]
    zf={tuple(ast.literal_eval(s)) for s in re.findall(r"^factor (\[[^\n]+\]) compressed determinant \[[^\n]+\] unit; excludes trace-zero here$",ztext,re.M)}
    from flint import fmpz_mod_poly_ctx
    F=fmpz_mod_poly_ctx(PRIME)
    g=F(list(rec["guarded exact r polynomial"]))
    assert g.degree()==36
    g=g.monic()
    fac=[f["coefficients"] for f in rec["retained residue factors"]]
    assert sorted(len(c)-1 for c in fac)==[2,2,9,23] and {tuple(c) for c in fac}==zf
    back=g**0
    for cs,f in zip(fac,rec["retained residue factors"]):
        u=F(list(cs))
        assert u.is_irreducible() and f["multiplicity"]==1
        assert not f["nonunit named"] and not f["nonunit inverse indices"]
        back*=u
    assert back==g
    env={"__file__":str(data[CHART]["replay.py"][0])}
    cp=data[CHART]["replay.py"][1].split("\nfrom pathlib import Path")
    assert len(cp)==2
    exec(compile(cp[0],"original lower Cramer Chart only","exec"),env)
    E={"__file__":str(psrc[0])}
    exec(compile(psrc[1].split('\nif __name__=="__main__":',1)[0],
                 "pinned midpoint univariate coefficient provider","exec"),E)
    try:
        raw,_=E["specialize"](E["exact_bytes"]())
    except E["Open"] as err:
        print("OPEN old literal coefficient prefix:",err)
        return
    kept=0
    for cs in fac:
        d=len(cs)-1
        try:
            ed,rank=field_check(data,env,raw,E["coeff"],cs)
        except Open as err:
            kept+=d
            print("OPEN factor",cs,":",err)
            continue
        good=all(v[0]==v[1] for v in rank.values())
        if not good:
            kept+=d
        print("factor",cs,"trace reduced degree",ed,"projective branch ranks",rank,
              "EMPTY" if good else "OPEN surviving match support")
    print("fixed midpoint nonzero-trace old inverse locus tested/retained",36,kept)
    if kept==0:
        print("EMPTY nonzero-trace paid midpoint only")
    print("No inference on singular old inverse branches or other exact t")

if __name__=="__main__":
    if len(sys.argv)!=1:
        raise SystemExit("one fixed authentic factor set")
    main()
    sys.stdout.flush()
    sys.stderr.flush()
    os._exit(0)
