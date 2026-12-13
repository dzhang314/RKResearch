"""One old-contact trace-zero rank over F61; no partner fit or tail replay."""
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import sys

PINS = {
  "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-literal-thirteen-quadratic-reverse-trace-fixed-61-selector": {
    "SHA256SUMS": "c6e8e42e3747c2184951f7547eeb9dc74b5c250b880ea34e3fbb24f827ca56f5",
    "replay.py": "b175d4129378b4050707cb8f77d9065c8fe7fd95c241eaed7425590eeea640bf",
    "receipt.txt": "ca85b9c7f49ba28f30872cc9e43643f865f54e0149260eb93340f0ddb69b2052",
    "RESULT.sha256": "3fc37d17c6c8aec1c99cc4686231c46b1ecd908755fd870fd8076517cb9f2496"
  },
  "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-literal-thirteen-quadratic-reverse-trace": {
    "SHA256SUMS": "05095047d0f0e84f85a37522fe70f3cfbf72eed953de1649194ecfba251d40c6",
    "README.md": "fb3b86841979355402da679011ac0f8b61ce348f504316abb0dc1e00656a5fb5"
  }
}
FIXTURE = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-literal-thirteen-quadratic-reverse-trace-fixed-61-selector"

def pinned_fixed_source():
    base=Path(__file__).resolve().parent.parent
    out=None
    for slug, files in PINS.items():
        for name,digest in files.items():
            file=base/slug/name
            data=file.read_bytes()
            assert sha256(data).hexdigest()==digest
            if slug==FIXTURE and name=="replay.py":
                out=file,data.decode("utf-8")
    assert out is not None
    return out

def start():
    path,src=pinned_fixed_source()
    cut="\n    try:\n        cs = env[\"pair_coeff\"](chart)\n"
    assert src.count(cut)==1
    prefix=src.split(cut,1)[0]+"\n    return f,env,K,x,R,chart,H,I,P,Theta,local,cv\n"
    run={"__file__":str(path)}
    exec(compile(prefix,str(path),"exec"),run)
    try:
        return run["main"]()
    except run["Open"] as exc:
        print("OPEN inherited guarded old row:",exc)
        return None

def audit():
    g=start()
    if g is None:
        return
    f,env,K,x,R,chart,H,I,P,Theta,local,cv=g
    t,xt=chart.t,chart.x10
    gcd,det=env["pgcd"],env["det"]
    inverse=env["inverse"]
    one,zero=K.one,K.zero
    assert t==K(60) and xt==K(28)
    z=x
    def compose(p,q):
        ans=R.zero
        for i in range(p.degree(),-1,-1):
            ans=ans*q+p.get((i,),zero)
        return ans
    def phys(p):
        return compose(p,z/t)
    def coeff(p,i):
        return p.get((i,),zero)
    D=(132*z**5-330*z**4+300*z**3-120*z*z+20*z-1)/132
    Q,T=phys(chart.Q).monic(),phys(chart.T).monic()
    z10=t*xt
    old=(z-t)*Q*T*(z-z10)
    T0=t*phys(Theta)
    if (gcd(old,old.diff(z)*(z-2*t)).degree()!=0 or
        gcd(D,D.diff(z)*(1-z)*(z-2*t)*T0).degree()!=0):
        print("OPEN literal clock, monic marker or fixed inverse guard")
        return
    assert phys(P).monic()==D
    assert gcd(phys(H),phys(I)).degree()==0
    t0inv=inverse(T0,D)
    ff=z*z*(2*t-z)
    ph=(z-t)*Q
    zsec=cv(f["zeta"])*(z-2*t)+t*cv(f["gamma"])/4
    secl=zsec/t
    VV=phys(chart.VT)%T
    Vh=ff/t**3
    if gcd(T,zsec*ph).degree()!=0 or ph(z10)==zero:
        print("OPEN exact old secant or tenth prefactor not paid")
        return
    assert ((VV-Vh)*zsec-z*ph/t**3)%T==0

    Hgx,Dgx=local(f["Hg"]),local(f["Dg"])
    lcx=local(f["Lc"])
    rhsx=cv(f["pi"])*lcx*cv(f["a"])*(x-cv(f["r"]))
    assert Hgx-chart.f(x)*Dgx==(x-1)*chart.Q*rhsx
    d10,l10=Dgx(xt),rhsx(xt)
    if d10==zero:
        print("OPEN actual tenth head denominator not paid")
        return
    assert d10*chart.v10==Hgx(xt)
    assert phys((x-1)*chart.Q)(z10)==ph(z10)/t**3
    assert d10*(chart.v10-chart.f(xt))==ph(z10)*l10/t**3

    def site_rows(cols):
        # Each supplied column consists of its true functions in the four groups.
        lit=[p(t) for p,_,_,_ in cols]
        har=[[coeff(p%Q,i) for _,p,_,_ in cols] for i in (0,1)]
        late=[[coeff(p%T,i) for _,_,p,_ in cols] for i in (0,1)]
        last=[p(z10) for _,_,_,p in cols]
        return [lit]+har+late+[last]
    def repeated(p):
        return (p,p,p,p)
    icols=[(-z**j,-Vh*z**j,-VV*z**j,-chart.v10*z**j) for j in range(3)]

    # Independent 6×4 full-profile recovery from the actual fixed-marker part.
    Hphys,Iphys=phys(H),phys(I)
    Hbar=Hphys%D
    elm=site_rows([repeated(D)]+icols+[repeated(-Hbar)])
    sol=None
    for js in combinations(range(6),4):
        sol=env["solve"]([elm[j][:-1] for j in js],[elm[j][-1] for j in js],one)
        if sol is not None:
            break
    if sol is None:
        print("OPEN six true contact rows lost the four-column pivot")
        return
    assert all(env["dot"](row[:-1],sol)==row[-1] for row in elm)
    assert Hbar+sol[0]*D==Hphys and sum((sol[i+1]*z**i for i in range(3)),R.zero)==Iphys

    # Six literal contacts on the trace-affine H subspace.
    B=inverse((1-z)**3*(z-2*t),D)*T0%D
    BZ=z*B%D
    literal=site_rows([repeated(B),repeated(BZ),repeated(D)]+icols)
    detlit=det(literal,one)

    # The independent compressed 3 trace + 2 secant + 1 tenth rows.
    hh=[ff*z**j for j in range(3)]+[ph*z**j for j in range(3)]
    trace_cols=[((1-z)**3*(z-2*t)*hh_j*t0inv)%D for hh_j in hh]
    late_cols=[-z*z**j for j in range(3)]+[zsec*z**j for j in range(3)]
    xrow=[-l10*z10**j for j in range(3)]+[d10*z10**j for j in range(3)]
    packed=([[coeff(c,i) for c in trace_cols] for i in (2,3,4)]+
            [[coeff(c%T,i) for c in late_cols] for i in (0,1)]+[xrow])
    detpack=det(packed,one)
    assert (detlit==zero)==(detpack==zero)

    # Recheck all true old formula rows on the independently fitted actual H/I.
    Ic=Iphys/t**3
    Jc,Jrem=divmod(Hphys-ff*Ic,ph)
    assert Jrem==0 and Jc.degree()<=2
    actual=[coeff(Ic,i) for i in range(3)]+[coeff(Jc,i) for i in range(3)]
    assert all(env["dot"](row,actual)==zero for row in packed[3:])
    assert [env["dot"](row,actual) for row in packed[:3]]==[
            coeff(((1-z)**3*(z-2*t)*Hphys*t0inv)%D,i) for i in (2,3,4)]
    print("fixed 61/60/33, true X10",int(xt),"d10",int(d10),"l10",int(l10),
          "full H/I matches independent six-contact pivot",js)
    print("old-contact trace-zero determinants literal, compressed",int(detlit),int(detpack))
    if detpack==zero:
        print("OPEN trace-zero contact rank; no determinant nonidentity certified")
    else:
        print("NONZERO fixed determinant; finite exact degeneracy projection only")

if __name__=="__main__":
    if len(sys.argv)!=1:
        raise SystemExit("one fixed selector; no arguments")
    audit()
