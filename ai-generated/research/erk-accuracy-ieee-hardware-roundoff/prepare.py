#!/usr/bin/env python3
"""Freeze methods, application formulas, state ensemble and exact test designs.

All application formulas are reused from the existing RKResearch catalogues;
this work adds no census entries. Replaying run.py needs only the frozen JSON.
"""
from pathlib import Path
from fractions import Fraction as F
import json,random,math,sys,hashlib,os
import gmpy2 as G
BASE=Path(__file__).resolve().parent
W=BASE.parents[1]
BR=Path(os.getenv('RK_BENCHMARK',W/'rk-accuracy-benchmark-lane'))
FA=Path(os.getenv('RK_FACTOR',BASE.parent))
sys.path.insert(0,str(BR))
from tables import load,table,analyze

def dump(path,x):path.write_text(json.dumps(x,sort_keys=True,indent=1)+'\n')
def filehash(path):return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    pub=load()
    M={n:z for n,z in pub.items()if z['group']=='published'}
    for n,p,A,b in [
       ('Classical RK4',4,[[],['1/2'],[0,'1/2'],[0,0,1]],['1/6','1/3','1/3','1/6']),
       ('Three-eighths RK4',4,[[],['1/3'],['-1/3',1],[1,-1,1]],['1/8','3/8','3/8','1/8']),
       ('Explicit midpoint',2,[[],['1/2']],[0,1]),
       ('Heun RK2',2,[[],[1]],['1/2','1/2'])]:
        M[n]=dict(p=p,family=n,group='traditional',tab=table(A,b))
    methods={}
    for i,(n,m) in enumerate(M.items()):
        A,b=m['tab'];methods[n]=dict(index=i,**analyze(m),
            A=[list(map(str,r))for r in A],b=list(map(str,b)),c=[str(sum(r))for r in A])
    dump(BASE/'methods.json',methods)

    files=[BR/'structure_atlas/catalog.json',BR/'gaps/catalog.json',FA/'signed-new-holdout/catalog.json']
    sources=[json.loads(p.read_text())for p in files]
    # Distinct model mechanisms; source holdout has no parameter or mesh duplicates.
    selection=[(0,'thermal-nosé-hoover'),(0,'separate-field-dc-machine'),
       (0,'rosenbrock-gradient'),(0,'capacity-competition'),(0,'resonant-three-wave-envelope'),
       (0,'ou-second-moment'),(0,'coupled-modal-beam'),(0,'allen-cahn-periodic'),
       (1,'noncommuting-linear-time'),(2,'cattaneo-thermal-flux-memory')]
    # The two final cases come from different previously released source blocks.
    rng=random.Random(0x524B5F49454545);models=[]
    for i,(k,n) in enumerate(selection):
        z=next(x.copy()for x in sources[k]if x['id']==n)
        z['index']=i;z['block']='atlas'if k==0 else 'external'
        z['sourcePacket']=['erk-accuracy-measures-application-atlas','gap-catalogue','erk-accuracy-signed-new-holdout'][k]
        z['sourceCatalogueSHA256']=filehash(files[k])
        x0=list(map(F,z['x0']));d=len(x0)
        states=[]
        # Underlying exact rational states. Round independently to binary32 and binary64;
        # do not obtain the former via an intermediate float64 cast.
        for j in range(32):
            jitter=lambda:F(rng.getrandbits(80)-2**79,2**82)
            y=[x+max(abs(x),F(1,2))*jitter()for x in x0]
            t=F(1,2)+jitter()
            states.append(dict(id=j,t=str(t),y=list(map(str,y))))
        # Mantissa-rich ensemble in a fixed small box; not a probability sample of natural data.
        z['states']=states
        h=F(z['h'])
        z['stepDesign']=[str(h),str(h*F(4,5)),str(h/128),str(h/160)]
        models.append(z)
    dump(BASE/'models.json',models)
    gm=['Explicit midpoint','Classical RK4','Three-eighths RK4','Cash-Karp 5','Dormand-Prince 5','Verner 65 (6)']
    gc=['thermal-nosé-hoover','separate-field-dc-machine','noncommuting-linear-time','cattaneo-thermal-flux-memory']
    D=dict(scope='Fixed-step direct Butcher native IEEE binary32/64. No new smooth ODE census count.',
      primaryMethods=list(methods),modelIDs=[z['id']for z in models],stateDrawsPerModel=32,
      q=[24,53],formatBits=[32,64],policies=['separate','fused-sums','fused-updates','fused-both'],
      policyDetails='bit0: FMA coefficient-times-slope plus accumulator for each nonzero row/output weight; bit1: FMA h*sum+y for stage/final state and c*h+t clock. All RHS operations strict separate; h*output-sum recorded separately for increment channel under all policies.',
      storage='Exact rational A,b,c independently RN-even once to each format. c_i=sum of original A-row. State, starting clock, h independently rounded from exact rational states and h. Same stored ODE inputs and dyadic RHS constants in all arithmetic/quantization references. All stages including terminal zero-weight stage; skip exact zero RK coefficients.',
      reference='Exact intended-table and stored-table mathematical increments approximated at 192-bit precision, independently replayed at 320 bits. Exact binary MPFR operation replay with IEEE exponent limits and gradual underflow. Selected outward interval reference and exact rational integer tie-even operations as independent check.',
      hLabels=['base-dyadic','base-nondyadic','small-dyadic','small-nondyadic'],
      globalDesign={'methods':gm,'modelIDs':gc,'stateIDs':[0,16],'steps':[16,64,256],'target':'1/4',
        'clock':'Uniform exact dyadic h=T/N; prescribe rounded t_n=RN(t0+n*h) in all implementations and references, not cumulatively updated.'},
      arithmeticMetrics='Increment error vs same stored tableau increment; final stored-state error vs same exact stored-tableau map; coefficient error storage-only vs ideal tableau. Norms normalize by u times exact stored increment norm (or exact stored state norm); two disjoint state halves and whole model/pedigree weights. Separate exact-zero controls.',
      scoreCandidates=['static K0 with FMA accumulation mask','conditional finite-step first-order independent relative and absolute binade perturbation energies; full RHS operation tape, no learned coefficients'],
      frozenBeforeNativeRun=True)
    dump(BASE/'design.json',D)
    (BASE/'DESIGN.sha256').write_text(''.join(f'{filehash(BASE/n)}  {n}\n'for n in ('design.json','models.json','methods.json')))
    print(len(methods),'ordinary exact methods,',len(models),'existing formulations, frozen')
if __name__=='__main__':main()
