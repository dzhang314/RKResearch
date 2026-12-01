"""Signed scalar mass attachment on all verified physical eighth branches."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from math import prod
from runpy import run_path

root=Path(__file__).resolve().parent.parent
with redirect_stdout(StringIO()):
    mt=run_path(str(root/"dirk14-degree-six-grade-eight-matched-eighth/replay.py"))
Q,O,I,ev,hull,mul,add,scale,sub,BB,oldsites=(
    mt[k] for k in ("Q","O","I","ev","hull","mul","add","scale","sub","BB","oldsites"))

def solve6(rows, rhs):
    a=[list(r)+[q] for r,q in zip(rows,rhs)]
    for i in range(6):
        js=[j for j in range(i,6) if 0 not in a[j][i]]
        assert js
        j=max(js,key=lambda k:abs(a[k][i]).mid())
        a[i],a[j]=a[j],a[i]
        d=a[i][i]
        a[i]=[v/d for v in a[i]]
        for j in range(6):
            if i!=j:
                k=a[j][i]
                a[j]=[v-k*u for v,u in zip(a[j],a[i])]
    return [r[-1] for r in a]

def scalar_gate(xs, hs, us, eta, D):
    L=hull([eta*x for x in xs])
    ms=[[sum((L[m]*sum((b/(j+m-k+l+1) for j,b in enumerate(BB)),O)
             for m in range(k+1,8)),O) for k in range(7)] for l in range(3)]
    assert 0 not in ms[0][1]
    rho,sigma=ms[1][1]/ms[0][1],ms[2][1]/ms[0][1]
    M1=sub(ms[1],scale(ms[0],rho))
    M2=sub(ms[2],scale(ms[0],sigma))
    assert 0 not in M1[2]
    kappa=M2[2]/M1[2]
    M2=sub(M2,scale(M1,kappa))
    mm=[[O]*i+[m[k]*eta**(k-i) for k in range(i,7)] for i,m in enumerate([ms[0],M1,M2],1)]
    omitted=max((i for i,x in enumerate(xs) if 0 not in ev(D,x)),
                key=lambda i:abs(ev(D,xs[i])).mid())
    rows=[[ev(mm[0],x),ev(mm[1],x),I,-x/h,-x*x/h,-x*x*x/h]
          for i,(x,h) in enumerate(zip(xs,hs)) if i!=omitted]
    sol=solve6(rows,[-ev(mm[2],x) for i,x in enumerate(xs) if i!=omitted])
    t1=eta*sol[1]-kappa
    t0=eta**2*sol[0]-rho*t1-sigma
    tau=eta**3*sol[2]-(t0*ms[0][0]+t1*ms[1][0]+ms[2][0])
    Qh=scale(sol[3:],eta**3)
    assert 0 not in Qh[-1]
    T=[t0,t1,I]
    phi4=hull(xs[:4])
    high=[us[i]*ev(Qh,xs[i])/(hs[i]*ev(phi4,xs[i])) for i in range(4,7)]
    beta=(high[1]-high[0])/(xs[5]-xs[4])
    alpha=high[0]-beta*xs[4]
    assert 0 in alpha+beta*xs[6]-high[2]
    Sh=mul(phi4,[alpha,beta])
    return T,tau,Qh,Sh,t1*t1-4*t0


kept=[]
for case in mt["kept"]:
    eta=case["eta"]
    xs,hs,us=(case[k][1:] for k in ("X","H","U"))
    T,tau,Qh,Sh,ds=scalar_gate(xs,hs,us,eta,case["D"])
    assert Q(".11")<ds<Q("1.01")
    rr2=[(-T[1]+i*ds.sqrt())/2 for i in (-1,1)]
    assert all(0 in ev(T,x) for x in rr2)
    sites=[O]+[eta*x for x in xs]+rr2
    allnodes=sites+oldsites
    diff=[a-b for i,a in enumerate(allnodes) for b in allnodes[:i]]
    assert all(0 not in v for v in diff)
    masses=[sum((s/(j+1) for j,s in enumerate(hull(allnodes[:i]+allnodes[i+1:]))),O)+tau
            for i in range(15)]
    weights=[v/prod(x-y for j,y in enumerate(allnodes) if i!=j)
             for i,(x,v) in enumerate(zip(allnodes,masses))]
    assert all(0 not in v for v in masses+weights)
    assert all(0 in (sum((b*x**j for b,x in zip(weights,allnodes)),O)-I/(j+1)) for j in range(14))
    yy=[x/eta for x in sites]
    H=[y*ev(Qh,y)/v for y,v in zip(yy,masses)]
    U=[y*ev(Sh,y)/v for y,v in zip(yy,masses)]
    assert all(0 in v-w for v,w in zip(H,case["H"]))
    assert all(0 in v-w for v,w in zip(U,case["U"]))
    assert all(0 not in v for v in H[1:])
    for n,seq in ((6,H),(3,U)):
        assert all(0 in sum((b*a*ev(BB,x)*x**j for b,a,x in zip(weights,seq,sites)),O) for j in range(n))
    # Cross-check both actual old relations on the newly attached tail heights.
    for p in mt["old"]["basis"]:
        pp=[c*eta**j if j else O for j,c in enumerate(p)]
        q=[sum((c*mt["qqs"][j-1][i] for j,c in enumerate(pp) if j),O) for i in range(4)]
        al=sum((c*mt["als"][j-1] for j,c in enumerate(pp) if j),O)
        assert all(0 in (ev(pp,y)+h*ev(q,y)+al*u) for y,h,u in zip(yy,H,U))
    kept.append(dict(case,T=T,tau=tau,Qh=Qh,Sh=Sh,tail=rr2,masses=masses,
                     sites=sites,weights=weights,attachedH=H,attachedU=U))
assert len(kept)==17
print("All 17 signed scalar H systems have live six-by-six pivots; the remaining H and U contacts follow exactly.")
print("Both actual tail roots real and disjoint on all 17, discriminants in (.11,1.01); all 255 individual cardinal weights live.")
print("All 17 original degree-13 scalar rules, full H/U cofactor moments, and both old input relations on all ten new labels.")
