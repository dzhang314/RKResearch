from families import *
import random
FORMATS=[11,16,24,32,53,80,113];EXPS=list(range(4,45,2));PHASES=[Q(1),Q(3,5)]
CONTROLS=['Classical RK4','Three-eighths RK4','Butcher 5','Cash-Karp 5','Dormand-Prince 5','Butcher 6','Verner 65 (6)']
def main():
 I=REPO/'erk-accuracy-ieee-hardware-roundoff';S=REPO/'erk4-independent-signed-residual-holdout/catalog.json'
 a=json.loads((I/'models.json').read_text())+json.loads(S.read_text());T0=json.loads((I/'methods.json').read_text())
 ids=['thermal-nosé-hoover','separate-field-dc-machine','rosenbrock-gradient','capacity-competition','ou-second-moment','resonant-three-wave-envelope','coupled-modal-beam','allen-cahn-periodic','cattaneo-thermal-flux-memory','primal-dual-constraint-flow']
 rng=random.Random(240671);M=[]
 for i,n in enumerate(ids):
  z=next(x.copy()for x in a if x['id']==n);z['index']=i;z['selection']='discovery'if i<6 else 'holdout'
  x=[Q(round(Q(v)*512),512)for v in z['x0']];Y=[[str(v+Q(rng.randrange(-64,65),512))for v in x]for j in range(8)]
  z['frozenStates']=Y;z['hs']=list(map(str,(Q(z['h'])/2,Q(z['h'])/16,Q(z['h'])/128)))
  z.pop('states',None);z.pop('stepDesign',None)
  with G.context(precision=11):assert all(Q(G.mpfr(Q(v)))==Q(v)for y in Y for v in y)
  M.append(z)
 dump(BASE/'models.json',M);T={};groups={}
 for n in CONTROLS:
  t=load(T0[n]);p=T0[n]['order'];r=rel(t,p+2);assert not any(v for row in r[:p]for v in row)and any(r[p])
  T[n]=dict(family=n,kind='ordinary',order=p,target=p,**store(t))
 for n,(p,o,r,k)in FAMILIES.items():
  groups[n]=[]
  for a in PHASES:
   for j in EXPS:
    e=a*Q(2)**-j;v,br=h_family(e)if n=='p5-H'else (make(n,e),None);z=rel(v,p+2)
    assert not any(x for row in z[:o]for x in row)and any(z[o])
    if n=='p5-H':assert all(x==0 for t,x in zip(trees(5),z[4])if len(t)==1)
    if n=='p6-exact5':assert max(map(abs,z[5]))==e
    key=f'{n}::{a}::{j}';groups[n].append(key);T[key]=dict(family=n,kind='near',order=o,target=p,eps=str(e),phase=str(a),exponent=j,leadingRate=r,firstDefectGrade=k,rootBracket=br,**store(v))
  print(n,len(groups[n]),flush=True)
 gzwrite(BASE/'tableaux.json.gz',T)
 D=dict(families=FAMILIES,gridExponents=EXPS,epsilonPhaseMultipliers=list(map(str,PHASES)),groups=groups,ordinaryControls=CONTROLS,
  precisions=FORMATS,models=ids,discovery=ids[:6],holdout=ids[6:],states=8,stepDesign='previous base / 2,16,128 (dyadic)',
  scope='Fixed-step local autonomous polynomial IVPs, same dyadic initial states across q; no new application census or classical higher-order claim.',
  arithmetic='MPFR RNE with broad exponent range, not native/IEEE finite exponent; direct prescribed operation tape.',
  channels=['ideal vs exact flow','coefficient storage only','arithmetic after storage','total vs flow'],
  controls=['raw independent rounded A,b','same-rounded-table grouped arithmetic','independent rounded sum/second coefficient representation, different stored map'],
  grouping='For rows >=3 use (a_i1+a_i2)k1+a_i2(k2-k1); output last pair similarly. Sum either exact already-stored dyadic or exact intended coefficients then round separately.',
  validation='No-fit candidate scores; discovery-selected epsilon tested on whole heldout model formulations, finite grid only. Exact order residuals separate from flow error.')
 dump(BASE/'design.json',D)
 paths=['design.json','models.json','tableaux.json.gz'];(BASE/'DESIGN.sha256').write_text(''.join(hashlib.sha256((BASE/n).read_bytes()).hexdigest()+'  '+n+'\n'for n in paths))
 print(len(T),'tableaux')
if __name__=='__main__':main()
