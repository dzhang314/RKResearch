import contextlib,io,runpy
from pathlib import Path
with contextlib.redirect_stdout(io.StringIO()):
    s=runpy.run_path(str(Path(__file__).resolve().parent.parent/
      "erk12-late-surplus-one-adjoint-fifteen-clock-gauss-exclusion/check.py"))
S=s['S'];p=s['p'];r=s['r'];t=s['t'];x=s['x'];H=s['H'];I=s['I']
at,det,add,interpolate=[s[k] for k in ('at','det','add','interpolate')]
n=m=0
for w in s['roots']:
    if 2*w%p==1:continue
    g=[w*(1+v*s['rad'])*pow(2,-1,p)%p for v in (-1,0,1)]
    ht=H.subs(t,w)
    h=[{a:at(ht.subs(r,j),a) for a in g} for j in range(3)]
    e=interpolate([at(S.integrate(ht.subs(r,j),x),w) for j in range(3)])
    assert e.degree()==2
    for a in g:
        assert det([I(1,a),add((1,I(2,w)),(-a,I(1,w))),
                           add((1,I(3,w)),(-a,I(2,w)))]);n+=1
        for b in (v for v in g if v!=a):
            row2=add((1,I(2,b)),(-a,I(1,b)))
            row3=add((1,I(3,w)),(-(a+b),I(2,w)),(a*b,I(1,w)))
            vals=[det([I(1,a),add((v[a],row2),(-v[b],I(2,a))),row3]) for v in h]
            assert S.gcd(e,interpolate(vals)).degree()==0;m+=1
assert (n,m)==(12,24)
print("Replayed 48 + 96 distinct-fixed-stage gates and all 24 final Gauss-order gates.")
print("Shared first clean fixed/minimal donor: 12 determinants nonzero and 24 pole gcds equal one.")
