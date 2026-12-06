"""Prospective no-fit signed adaptive-work holdout, separate from fixed-grid test."""
from pathlib import Path
import hashlib,json,gzip
from gmpy2 import mpq as Q
L=Path(__file__).resolve().parent
METHODS=('Sharp9','Tsitouras9','Curtis10','Feagin10','Ono10','HeHuangQD10','Stepanov10',
 'RKResearchERK11-min17','ERK11-signed25','ERK11-weighted23','Feagin12-nearby','Ono12','HeHuangQD12','RKResearchERK12-upper20')
MODEL_IDS=('gle-exponential-memory','bouc-wen-positive-branch','moving-mesh-equidistribution',
 'periodic-ionic-electrodiffusion','nonlocal-aggregation-gradient')
FORMAL_BITS=448
PATH_INTERVALS=64
MESH_TICKS=2**24
BITS=192
CHECK_BITS=256
MAX_RHS=16384
K=(5,7,9)
def read(p):return json.load(gzip.open(p,'rt'))if str(p).endswith('.gz')else json.load(open(p))
def dump(p,x):Path(p).write_text(json.dumps(x,sort_keys=True,indent=1,allow_nan=False)+'\n')
def wr(p,x):
 with gzip.GzipFile(p,'wb',mtime=0)as f:f.write(json.dumps(x,sort_keys=True,separators=(',',':'),allow_nan=False).encode())
def digest(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def inputs(repo,model_packet):
 R=Path(repo);B=Path(model_packet);S0=read(R/'erk-accuracy-fixed-rhs-work'/'scores.json');S={k:S0[k]for k in METHODS}
 M0={x['id']:x for x in read(B/'catalog.json')};M=[dict(M0[k],horizon=str(8*Q(M0[k]['h'])))for k in MODEL_IDS]
 assert len(S)==14 and len(M)==5 and all(Q(m['horizon'])==Q(1,4)for m in M)
 source={f:digest(B/f)for f in ('catalog.json','program.py','references.json.gz','structural-audit.json','models.py','model-checks.json')}
 H={'methodSources':{str(p.relative_to(R)):digest(p)for p in (R/'erk-accuracy-fixed-rhs-work'/'scores.json',
 R/'erk-accuracy-canonical-conditioning-empirical'/'catalog.py',R/'erk-accuracy-canonical-conditioning-empirical'/'conditioning.py',
 R/'erk-accuracy-scalar-minimax-profile'/'scalar_profile.py',R/'erk-accuracy-scalar-minimax-profile'/'scalar-input-hashes.json',
 R/'erk-accuracy-scalar-minimax-profile'/'scalar-groups.json.gz')},'modelSources':source}
 D={'scope':'Prospective held-out model block supplied/frozen by the independent benchmark worker. Five existing mechanisms; no new application or method count by this adaptive study. All selected tableaux pre-existing, independent same-order-family comparisons exclude signed25/weighted23 pair. No fits or new unconditional score.',
    'methods':[{k:v for k,v in S[m].items()if k in ('order','family','group','literalStages','usedStages')}|{'method':m}for m in METHODS],
    'models':[{'id':m['id'],'domain':m['domain'],'dimension':m['dimension'],'horizon':m['horizon'],'initial':m['states'][0],'source':m['source'],'guardCount':len(m['guards'])}for m in M],
    'reference':'Reuse independently certified base endpoint. New path samples from generic exact rational Taylor residual-tube certificate (degree 48, 448-bit arithmetic, 64 equal intervals); all state boxes at nodes, overlap old endpoint and validate every guard tube. High precision Arb formal local coefficients of h^r at each node: intended exact tableau, augmented autonomous clock, direct truncated RK recurrence (no fitted parameters). Check residual intervals through p contain zero, and signed principal coefficients using second extraction route on frozen subset. Estimate integral by composite Simpson on 32 and 64 nodes; refinement discrepancy disclosed, not rigorous quadrature bound.',
    'prediction':'Principal signed local coefficient d(y) of h^(p+1), physical RMS. No-fit leading work cost (3s−1)/(0.9 tau^(1/(p+1))) * integral (||d||/2^p)^(1/(p+1)) dt. Compare actual absolute log cost discrepancy and same-order independent-family work ratios against stage count and intrinsic unscaled L∞/conventional L2. Omit unresolved nonzero principal norm, never substitute fitted grade. Freeze predictor file/hash before solves. Domain/model weighting, all exclusions explicit.',
    'solve':'One full and two half steps, accept actual two-half output, no Richardson extrapolation. MPFR nearest-even direct Butcher separated operations, exact rational estimator on increments / (2^p−1), augmented time coordinate and physical RMS, same I-controller safety .9 exponent 1/(p+1), clamps [1/5,5], initial macro step T/4, exact integer nearest-even ticks on 2^24 lattice. All RHS stages/endpoints strict model guards; failed trial partial calls counted. Reuse initial slope across full/half and rejections; no FSAL across accepted outputs. Exact high-precision rounding of rational/algebraic/enclosed tableau; initial states and model coefficients may be nondyadic, converted at q192. Independent q256 replay tightest completed accepted grids to quantify negligible rounding relative to actual errors. Cap 16384 actual calls per trajectory; no artificial endpoints on failures.',
    'formatBits':BITS,'checkBits':CHECK_BITS,'formalBits':FORMAL_BITS,'referencePathIntervals':PATH_INTERVALS,
    'stepTicks':MESH_TICKS,'maxRHS':MAX_RHS,'normalizedToleranceExponents':[int(k)for k in K],
    'toleranceRule':'tau = 2^(-k(p+1)) for k in [5,7,9]; predeclared uniform normalized local scale across orders, no per-method tuning. At same p same local tolerance.'}
 return M,S,D,H
if __name__=='__main__':
 import argparse
 p=argparse.ArgumentParser();p.add_argument('--repo',required=True,type=Path);p.add_argument('--models',required=True,type=Path);a=p.parse_args()
 M,S,D,H=inputs(a.repo,a.models);dump(L/'design.json',D);dump(L/'input-hashes.json',H);print(digest(L/'design.json'),digest(L/'input-hashes.json'))
