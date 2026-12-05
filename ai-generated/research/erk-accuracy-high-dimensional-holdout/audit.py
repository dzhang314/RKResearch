#!/usr/bin/env python3
"""Exact support audit, relative to the prior 244-template census, not arbitrary conjugacy."""
from models import load,Q,BASE
from pathlib import Path
import os,json,gzip,hashlib,collections
W=Path(os.getenv('RK_WORKSPACE',BASE.parents[1]));BR=Path(os.getenv('RK_BENCHMARK',W/'rk-accuracy-benchmark-lane'))
F=Path(os.getenv('RK_FACTOR',W/'rk-accuracy-factors-lane'))
def read(p):
    b=p.read_bytes();return json.loads(gzip.decompress(b)if b[:2]==b'\x1f\x8b'else b)
def fp(rows):
    # Same coarse necessary invariant as census.fp for dimension > 6.
    d=len(rows);assert d>6
    supp=[]
    for r in rows:
        m=[]
        for k,c in r.items():
            if not c:continue
            a=[0]*(d+1)
            for j in k:a[j]+=1
            m.append(tuple(a))
        supp.append((tuple(m),((0,)*(d+1),)))
    code=tuple(sorted(tuple(tuple(sorted((m[-1],m[i],tuple(sorted(m[:i]+m[i+1:-1])))for m in p))for p in row)for i,row in enumerate(supp)))
    return hashlib.sha256(repr((d,'polynomial',code)).encode()).hexdigest()[:24]
def changed(rows):
    d=len(rows);p=[(d-1-i)for i in range(d)]+[d]
    q=[Q((-1 if i%3==1 else 1)*(i%3+1),i%2+1)for i in range(d)]+[Q(3,2)]
    R=[{}for _ in rows]
    for i,r in enumerate(rows):
        for k,c in r.items():
            v=c*q[p[i]]/q[-1]
            for j in k:v/=q[p[j]]
            R[p[i]][tuple(sorted(p[j]for j in k))]=v
    return R
paths=[Path(os.getenv('RK_CENSUS_FILE',BR/'census'/'census-results.json.gz')),
       Path(os.getenv('RK_CENSUS_INCREMENT',BR/'gaps'/'census-increment.json')),
       Path(os.getenv('RK_ANALYTIC_CENSUS_FILE',BR/'analytic_census'/'analytic-census.json.gz')),
       Path(os.getenv('RK_PRIOR_STRUCTURAL_AUDIT',F/'signed-new-holdout'/'deliverable'/'structural-audit.json'))]
old=read(paths[0])['rows']+list(read(paths[1])['additional'].values())+read(paths[3])['rows']
P=collections.defaultdict(list)
for r in old:
    if 'signature'in r:P[r['signature']].append(r['id'])
ana=read(paths[2])
for k,v in ana['examples'].items():P[k].extend(v if isinstance(v,list)else [str(v)])
for s in load():
    h=fp(s.rows);assert h==fp(changed(s.rows))
# Independent byte check against one already published greater-than-six polynomial.
import sys
sys.path.insert(0,str(Path(os.getenv('RK_CENSUS_DIR',BR/'census'))))
import census as C
atlas=read(Path(os.getenv('RK_ATLAS_CATALOG',BR/'structure_atlas'/'catalog.json')))
a=next(s for s in atlas if s['id']=='allen-cahn-periodic')
vars,expr=C.atlas(a);kind,hashold,degree,rule=C.fp(vars,expr)
r=[]
for poly in expr:
    row={}
    for k,c in C.sp.Poly(poly,*vars).terms():row[tuple(j for j,n in enumerate(k)for _ in range(n))]=Q(str(c))
    r.append(row)
assert fp(r)==hashold, (fp(r),hashold)
reasons={
 'fractional-nonlinear-porous-ring':'Dense distance-weighted difference of squared states; not the previous local porous/Richards, graph logarithmic-mean, or linear heat kernels.',
 'forced-nonlinear-thermoelastic':'Nonlinear mechanical work exchanged with the thermal variable and wave/diffusion dynamics together; not Cattaneo heat flux or a reduced single-mode oscillator.',
 'planar-four-velocity-broadwell':'Two-dimensional discrete velocity streaming and reversible opposite-pair collisions; not one reaction network or a compartment cascade.',
 'driven-kinetic-fokker-planck':'Phase-space x/velocity transport with velocity diffusion and explicitly driven drift; not OU moment closure or different dimension of the four-velocity collision law.',
 'forced-vorticity-fourier-galerkin':'Nonlocal inverse-Laplacian velocity and dealiased quadratic Fourier convolution; not Burgers, KdV or point-vortex particle dynamics.'}
res=[]
for s in load():
    h=fp(s.rows)
    res.append(dict(id=s.id,kind='polynomial',signature=h,degree=max(len(k)for r in s.rows for k in r),
                    dimension=s.d,coordinateReplay=True,oldCollisions=P.get(h,[]),
                    scientificDistinction=reasons[s.id]))
new={r['signature']for r in res if not r['oldCollisions']}
count=read(paths[3])['newConservativeTotal']
ans=dict(priorConservativeCount=count,newSignatureCount=len(new),newCount=count+len(new),rows=res,
         fullOldPolynomialReplay=dict(id=a['id'],signature=hashold),
         inputs={p.name:hashlib.sha256(p.read_bytes()).hexdigest()for p in paths},
         scope='Coordinate support, known lineages, frozen ledger; no inequivalence under arbitrary nonlinear conjugacy.')
(BASE/'structural-audit.json').write_text(json.dumps(ans,sort_keys=True,indent=1)+'\n')
print(json.dumps(ans,indent=1))
