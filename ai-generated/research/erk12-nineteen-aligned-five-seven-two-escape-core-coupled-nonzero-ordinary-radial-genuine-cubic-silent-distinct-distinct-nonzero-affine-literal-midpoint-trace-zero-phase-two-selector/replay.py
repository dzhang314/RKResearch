"""Four already-authenticated midpoint factors, original trace-zero rank only."""
from hashlib import sha256
import json
import os
from pathlib import Path
import resource
import sys

PINS = {
  "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-literal-midpoint-exact-r-support-phase-one-selector": {
    "SHA256SUMS": "8257076daa84184a93ae842c13cdc06d682f27ef427c1d1fc86c3b18925ee211",
    "replay.py": "61f30461c8f7186f4ce7f06a2b6fa9e18c444aa49367f7eb5d5f9f20e1f3956d",
    "receipt.txt": "e0b1156a20ad54ab38d5b0ee8d24672936567f7400aa69f2a432d4699b326e85",
    "RESULT.sha256": "7ecbd5252f04ddc9c2a52c0b8c6b8f2300bbdf1e8c74d935824b9a9e77d1752f"
  },
  "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-trace-zero-six-contact-fixed-61-selector": {
    "SHA256SUMS": "61a0c88aca24df84738407ab9bf0501358d4e15fd1160d3b3568ab829c00d3de",
    "README.md": "0aa6c4dfe9c81b0dbb91cd6453a13b38946a4186957441a9faf91e1568fc7f82",
    "receipt.txt": "ae3b4f3de9fdb7bfa47be639e8f94903ad6d5417b99077a91857bb496e3b3bbd",
    "RESULT.sha256": "8fc7f6b5a1ddc16ffafd96950d2488bf7a59b5386f0638503cab14b62adc27a7"
  }
}
PHASE1 = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-literal-midpoint-exact-r-support-phase-one-selector"
PRIME=61
_KEEP=[]

class Open(Exception):
    pass

def need(p,s):
    if not p:
        raise Open(s)

def pins():
    base=Path(__file__).resolve().parent.parent
    raw={}
    for slug,fs in PINS.items():
        raw[slug]={}
        for name,value in fs.items():
            path=base/slug/name
            b=path.read_bytes()
            assert sha256(b).hexdigest()==value
            raw[slug][name]=(path,b.decode("utf-8"))
    return raw[PHASE1]

def det(M,K):
    zero,one=K(0),K(1)
    a=[row[:] for row in M]
    value=one
    for i in range(len(a)):
        j=next((j for j in range(i,len(a)) if a[j][i]!=zero),None)
        if j is None:
            return zero
        if i!=j:
            a[i],a[j]=a[j],a[i]
            value=-value
        pivot=a[i][i]
        value*=pivot
        for n in range(i+1,len(a)):
            f=a[n][i]/pivot
            for k in range(i+1,len(a)):
                a[n][k]-=f*a[i][k]
            a[n][i]=zero
    return value

def inv(p,g,R):
    a,b=g,p%g
    u,v=R([0]),R([1])
    while not b.is_zero():
        q,c=divmod(a,b)
        a,b=b,c
        u,v=v,u-q*v
    need(a.degree()==0,"fixed polynomial inverse not paid")
    return (u*(1/a[0]))%g

def one_field(raw,co,f):
    from flint import fq_default_ctx,fq_default_poly_ctx
    K=fq_default_ctx(modulus=f,var="a",fq_type="FQ_NMOD")
    R=fq_default_poly_ctx(K)
    _KEEP.extend((f,K,R))
    zero,one=K(0),K(1)
    r=K.gen()
    def ate(cc):
        v=zero
        for a in reversed(cc):
            v=v*r+K(int(a)%PRIME)
        return v
    assert ate(list(map(int,f.coeffs())))==zero
    def rf(v):
        d=ate(co(v.d))
        need(d!=zero,"literal rational coefficient denominator nonunit")
        return ate(co(v.n))/d
    def poly(p):
        return R([rf(p[i]) for i in range(p.degree()+1)]) if p.degree()>=0 else R([zero])
    def cf(p,i):
        return p[i] if i<=p.degree() else zero
    for name in ("r","r2","h2","Q2","j","lead","pi","B10"):
        need(rf(raw["guard"][name])!=zero,"old named residue guard "+name)
    for q in raw["sqs"]:
        need(rf(q)==zero,"literal old norm does not specialize to zero")
    t=one/2
    x=R.gen()
    Q,T=map(poly,(raw["Q"],raw["T"]))
    need(Q.degree()==T.degree()==2 and Q[2]==T[2]==one,"actual monic old quadratics")
    P,m=map(poly,(raw["P"],raw["m"]))
    need(P.degree()==5 and P(one)==zero and m(one)==zero and P(2*one)!=zero,
         "literal third marker and filled scale guard")
    j0,j1=(rf(raw["sqrs"][0][i]) for i in (0,1))
    need(j1!=zero,"actual affine tenth leader")
    xt=-j0/j1
    B10=poly(raw["B10"])
    need(B10.degree()==2 and B10(xt)==zero,"true tenth quadratic degree/root")
    need(all(poly(q)(xt)==zero for q in raw["sqrs"]),
         "original divided squares at the recovered literal tenth")
    old=(x-1)*Q*T*(x-xt)
    need(old.gcd(old.derivative()*x*(x-2)).degree()==0,
         "old singleton/filled residue labels not separated")
    d,g=poly(raw["Dg"]),poly(raw["Hg"])
    fh=x*x*(2-x)
    rhs=rf(raw["pi"])*poly(raw["Lc"])*rf(raw["a"])*(x-r)
    assert g-fh*d==(x-1)*Q*rhs
    d10,l10=d(xt),rhs(xt)
    need(d10!=zero and ((x-1)*Q)(xt)!=zero,"actual tenth head/division guard")
    v10=g(xt)/d10
    S=poly(raw["rr"])-poly(raw["qq"])*m
    need(v10*v10==S(xt)*v10+poly(raw["qq"])(xt)*P(xt),
         "original physical tenth square")
    assert d10*(v10-fh(xt))==((x-1)*Q)(xt)*l10

    # Physical Z coordinate in the same ring; no evaluation of H or I.
    z=x
    def compose(p,w):
        ans=R([zero])
        for i in range(p.degree(),-1,-1):
            ans=ans*w+p[i]
        return ans
    Qz,Tz=compose(Q,z/t).monic(),compose(T,z/t).monic()
    z10=t*xt
    D=(132*z**5-330*z**4+300*z**3-120*z*z+20*z-1)*(one/132)
    Psi=132*z**7*(one/7)-330*z**6*(one/6)+300*z**5*(one/5)-120*z**4*(one/4)+20*z**3*(one/3)-z*z*(one/2)
    need(compose(P,z/t).monic()==D and
         D.gcd(D.derivative()*(z-1)*Psi).degree()==0,
         "monic fixed marker and true midpoint inverse")
    tz=(z-1)*Psi
    J=inv(Psi,D,R)*(1-z)**3%D
    assert J==(1-z)**3*(z-2*t)*inv(tz,D,R)%D
    Zsec=rf(raw["zeta"])*(z-2*t)+t*rf(raw["gamma"])/4
    oldH=(z-t)*Qz
    need(Tz.gcd(Zsec*oldH).degree()==0 and oldH(z10)!=zero,
         "paid late secant / literal tenth prefactors")
    Fz=z*z*(2*t-z)
    cols=[Fz*z**i for i in range(3)]+[oldH*z**i for i in range(3)]
    high=[(J*c)%D for c in cols]
    late=[-z**(i+1)%Tz for i in range(3)]+[Zsec*z**i%Tz for i in range(3)]
    M=([[cf(c,i) for c in high] for i in (2,3,4)]
        +[[cf(c,i) for c in late] for i in (0,1)]
        +[[-l10*z10**i for i in range(3)]+[d10*z10**i for i in range(3)]])
    val=det(M,K)
    return [int(v)%PRIME for v in val.to_list()],val!=zero

def main():
    resource.setrlimit(resource.RLIMIT_CPU,(22,24))
    resource.setrlimit(resource.RLIMIT_AS,(768*1024**2,768*1024**2))
    data=pins()
    rec=json.loads(data["receipt.txt"][1].splitlines()[0])
    assert rec["exact t"]==[1,2] and rec["prime"]==PRIME
    assert not rec["canonical F specialization equality asserted"]
    assert rec["removed named exact guard branches"]==rec["inverse loci also removed from gcd, remain OPEN"]==[]
    assert len(rec["unresolved original scalar inverse polynomials"])==11
    from flint import fmpz_mod_poly_ctx
    F=fmpz_mod_poly_ctx(PRIME)
    G=F(list(rec["guarded exact r polynomial"]))
    assert G.degree()==36
    G=G.monic()
    wires=rec["retained residue factors"]
    assert sorted(len(d["coefficients"])-1 for d in wires)==[2,2,9,23]
    factors=[]
    whole=G**0
    for d in wires:
        assert d["multiplicity"]==1 and not d["nonunit named"] and not d["nonunit inverse indices"]
        f=F(list(d["coefficients"]))
        assert f.is_irreducible()
        whole*=f
        factors.append(f)
    assert whole==G
    path,src=data["replay.py"]
    mark='\nif __name__=="__main__":'
    assert src.count(mark)==1
    E={"__file__":str(path)}
    exec(compile(src.split(mark,1)[0],str(path),"exec"),E)
    try:
        raw,_=E["specialize"](E["exact_bytes"]()) # only literal univariate coefficient prefix
    except E["Open"] as err:
        print("OPEN phase 1 normalization not reproduced:",err)
        return
    kept=0
    for f in factors:
        cs=list(map(int,f.coeffs()))
        try:
            d,yes=one_field(raw,E["coeff"],f)
        except Open as err:
            print("OPEN factor",cs,":",err)
            kept+=f.degree()
            continue
        print("factor",cs,"compressed determinant",d,
              "unit; excludes trace-zero here" if yes else "OPEN zero determinant")
        if not yes:
            kept+=f.degree()
    print("exact midpoint phase-1 inverse locus: geometry tested/retained",36,kept)
    print("all eleven separate original inverse loci remain outside this result")
    if kept==0:
        print("EMPTY trace-identically-zero on the paid midpoint inverse locus only")

if __name__=="__main__":
    if len(sys.argv)!=1:
        raise SystemExit("one fixed exact scale; no arguments")
    main()
    # The whole exact run returned; avoid native FLINT destruction-order noise.
    sys.stdout.flush()
    sys.stderr.flush()
    os._exit(0)
