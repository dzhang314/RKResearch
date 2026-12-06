"""Prospectively frozen long adaptive high-order comparison."""
from pathlib import Path
import json,gzip,hashlib
L=Path(__file__).resolve().parent
# All high-order methods in the previously frozen fixed-work catalog;
# lower-order controls include an independent naturally same-R pair.
METHODS=('Dormand-Prince 5','Dormand-Prince 65 (6)','Verner 65 (6)',
 'Sharp9','Tsitouras9','Curtis10','Feagin10','Ono10','HeHuangQD10','Stepanov10',
 'RKResearchERK11-min17','ERK11-signed25','ERK11-weighted23',
 'Feagin12-nearby','Ono12','HeHuangQD12','RKResearchERK12-upper20')
MODEL_IDS=('ou-second-moment','coupled-modal-beam','separate-field-dc-machine',
 'rosenbrock-gradient','noncommuting-linear-time','cattaneo-thermal-flux-memory',
 'becker-doering-closed','cahn-hilliard-periodic','brockett-double-bracket')
TOLS={'24':[20,32,44],'53':[20,32,44,56],'113':[20,32,44,56]}
HORIZON_FACTOR=4;TICKS=2**20;INITIAL_TICKS=2**18;MAX_RHS=4096
HIGH=256;HI2=320
def read(p):return json.load(gzip.open(p,'rt'))if str(p).endswith('.gz')else json.load(open(p))
def wr(p,x):
 with gzip.GzipFile(p,'wb',mtime=0)as f:f.write(json.dumps(x,sort_keys=True,separators=(',',':'),allow_nan=False).encode())
def dump(p,x):Path(p).write_text(json.dumps(x,sort_keys=True,indent=1,allow_nan=False)+'\n')
def digest(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def inputs(repo):
 from gmpy2 import mpq as Q
 R=Path(repo);E=R/'erk-accuracy-embedded-adaptive';F=R/'erk-accuracy-fixed-rhs-work'
 models={m['id']:m for m in read(E/'models.json')}
 refs={v.split()[1]:v.split()[0]for v in (E/'EXPECTED.sha256').read_text().splitlines()}
 scores=read(F/'scores.json')
 M=[]
 for k in MODEL_IDS:
  m=models[k].copy();m['oldHorizon']=m['T'];m['horizon']=str(HORIZON_FACTOR*Q(m['T']))
  m['oldReferenceSHA256']=refs[f'reference-{m["index"]:02d}.json.gz'];m['initialState']=m['frozenStates'][0]
  M.append(m)
 S={k:scores[k]for k in METHODS}
 assert len(S)==17 and len(M)==9
 H={str(p.relative_to(R)):digest(p)for p in
    [E/'models.json',E/'design.json',E/'EXPECTED.sha256',E/'core.py',E/'rkstep.py',E/'truth_base.py',E/'reference.py',
     F/'scores.json',F/'design.json']}
 d={'methods':[{'method':k,'order':z['order'],'family':z['family'],'group':z['group'],
                'literalStages':z['literalStages'],'usedStages':z['usedStages']}for k,z in S.items()],
    'models':[{'id':m['id'],'priorIndex':m['index'],'domain':m['domain'],'sourcePacket':m['sourcePacket'],
       'sourceCatalogueSHA256':m['sourceCatalogueSHA256'],'oldHorizon':m['oldHorizon'],'horizon':m['horizon'],
       'physicalDimension':m['physicalDimension'],'dimension':len(m['variables']),
       'initialState':m['initialState'],'oldReferenceSHA256':m['oldReferenceSHA256'],
       'augmentedClock':bool(m.get('augmentedClock'))}for m in M],
    'tolerances':TOLS,'horizonMultiplier':HORIZON_FACTOR,'stepTickCount':TICKS,'initialMacroStepTicks':INITIAL_TICKS,
    'maxActualRHSCalls':MAX_RHS,'referenceBits':HIGH,'independentReplayBits':HI2,
    'acceptedOutput':'Two half steps, not Richardson-extrapolated. Full and first half share K1; reuse starting K1 on rejection; no FSAL across accepted output, no stage-pedigree reduction. Actual calls count every evaluated RHS, including rejected work. Traversed stage count matches fixed-work packet.',
    'errorEstimate':'Exact rational sum/difference of the three actual rounded increment vectors: physical RMS of (Delta_half1+Delta_half2−Delta_full)/(2^p−1). Final-state-difference estimate only diagnostic; no second adaptive variant. Acceptance uses exact squared RMS/tolerance comparison.',
    'controller':'Common I controller, exponent 1/(p+1), safety 9/10, factors [1/5,5], nearest-even integer ticks; exact rational decision verification. Initial T/4, clamp to remaining endpoint, reject failed numerical trial with factor1/5; no fit or per-method/state tuning.',
    'arithmetic':'MPFR wide exponent nearest-even significand q; direct Butcher separate operations; one independent coefficient conversion. Step lattice and half steps exactly representable at all q; initial frozen dyadics exact at all q. Nonautonomous time augmentation unchanged. No actual IEEE hardware claim.',
    'scope':'New longer adaptive protocol on previously catalogued equations and independently verified intended tableaux; zero new structure or family count. Short-to-moderate smooth horizons (four times the prior embedded adaptive horizon), not asymptotic long-time or population representative work. Natural equal-R p11 pair related lineage; p6 equal-R independent lower-order control. No new default measure.'}
 return M,S,d,H
