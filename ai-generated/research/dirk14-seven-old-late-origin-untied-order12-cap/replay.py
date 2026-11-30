"""Small exact three-proper-site support obstruction, with D2 entirely free."""
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations
from pathlib import Path

PARENT=Path(__file__).resolve().parent.parent/"dirk14-seven-old-late-origin-order-eleven"
spec=spec_from_file_location("geometry",PARENT/"geometry.py")
geo=module_from_spec(spec)
spec.loader.exec_module(geo)


def contact(G,proper,weights):
    """Return the four tested rows for any guarded ten-proper-site geometry."""
    X,Z,O=G.X,G.Z,G.O
    y=[O-v for v in proper]
    later=range(3,10)
    mu=[O/(G.ev(G.B,v)*G.pro(v-z for j,z in enumerate(y) if j!=i))
        for i,v in enumerate(y)]
    card=[G.pro(X-y[j] for j in later if j!=i)/
          G.pro(y[i]-y[j] for j in later if j!=i) for i in later]
    prim=lambda p:G.R.from_dict({(i+1,):a/(i+1) for (i,),a in p.items()})
    base=G.B*G.pro(X-v for v in y[:3])
    rows=[]
    for j in range(2):
        z=base*X**j
        nz=[G.J(prim(p)*z,O)/weights[i] for i,p in zip(later,card)]
        assert any(nz)
        for k in range(7):
            assert G.dot([weights[i]*(y[i]**k if k else O) for i in later],nz)==G.J(X**(k+1)*z,O)/(k+1)
        for k in range(2):
            rows.append([sum((mu[i]*y[i]**(k+d)*u for i,u in zip(later,nz)),Z)
                         for d in range(3)])
    return rows


def replay():
    a=tuple(map(geo.fmpq,("1/9","5/7","1/100","49/100")))
    G=geo.Geo(a,True)
    assert G.delta==geo.fmpq(478979,845000)
    assert len(set(G.proper))==10 and all(G.weights[2:])
    # The first proper reverse contact cannot have h=0.
    w=G.weights[-1]
    y=G.O-G.proper[-1]
    assert y and y!=G.O and -w*y*y/(4*(1-y))
    rows=contact(G,G.proper,G.weights[2:])
    assert len(rows)==4 and all(len(r)==3 for r in rows)
    ranks=[geo.o.rank([rows[i] for i in ix]) for ix in combinations(range(4),3)]
    assert ranks==[3]*4
    print("Both supported seven-site outputs match all seven exact adjoint moments.")
    print("Four causal contact rows on the three h-density coefficients; all triple ranks:",ranks)
    print("Proper h must vanish, contrary to the first live proper contact.")
    print("Fixed scalar/local-D1 geometry: no order twelve; D2 and D3 were not specialized.")


if __name__=="__main__":
    replay()
