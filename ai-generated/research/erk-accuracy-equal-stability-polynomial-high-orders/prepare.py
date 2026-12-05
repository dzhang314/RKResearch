"""Frozen high-order independent-parent corrections and existing-source heldouts."""
from core import *
import sys,random
def main():
 C=REPO/'erk-accuracy-measures-high-order-trajectory';sys.path.insert(0,str(C))
 from tables import load as oldload
 old=oldload();base={}
 for p,ns in [(7,['Fehlberg 7','Verner 7','Euler extrap 7','Butcher 6 doubled 7']),
               (8,['Fehlberg 8','Verner 8','Euler extrap 8','midpoint extrap 8'])]:
  for n in ns:
   z=old[n];base[n]=dict(p=p,pedigree=z['family'],panel=z['group'],source='erk-accuracy-measures-high-order-trajectory/published-tableaux.json'if z['group']=='published'else 'erk-accuracy-measures-high-order-trajectory/tables.py',**store(z['tab']))
 extra=[
 ('ERK9-rational-triple',9,'nine-six-opening-signed-triple','erk9-fourteen-rational-triple/tableau.json'),
 ('ERK9-moment-splice15',9,'nine-moment-splice','erk9-fifteen-rational-moment-splice/tableau.json'),
 ('ERK9-moment-splice16',9,'nine-moment-splice','erk-nine-moment-splice/tableau.json'),
 ('ERK10-mirror-original',10,'ten-rational-mirrored','erk10-sixteen-rational-mirror/tableau.json'),
 ('ERK10-mirror-compact',10,'ten-rational-mirrored','erk10-sixteen-rational-portfolio/theta-five-fourths.json'),
 ('ERK10-half-port17',10,'ten-reverse-port','erk10-seventeen-half-port/tableau.json'),
 ('ERK10-ten-clock18',10,'ten-reverse-port','erk10-eighteen-ten-clock/tableau.json'),
 ('ERK11-signed25',11,'eleven-signed-reverse','erk-signed-reverse/tableau-11.json'),
 ('ERK11-weighted23',11,'eleven-signed-reverse','erk-signed-reverse/tableau-11-weighted.json'),
 ('ERK11-offmesh20',11,'eleven-offmesh-forward-contact','erk12-f9-offmesh-half-terminal-eleven/tableau.json')]
 for name,p,f,src in extra:base[name]=dict(p=p,pedigree=f,panel='research-construction',source=src,**store(load(json.loads((REPO/src).read_text()))))
 T={}
 for n,z in base.items():
  U=load(z);p=z['p'];V,d,add=correction(U,p)
  assert poly(U)[:p+1]==tuple(Q(1,math.factorial(j))for j in range(p+1))
  w=dict(z,base=n,kind='uncorrected',stages=len(U[1]),R=list(map(str,poly(U))),sourceSHA256=sha(REPO/z['source']))
  T[n]=w
  T[n+'/matched']=dict(p=p,pedigree=z['pedigree'],panel=z['panel'],source=z['source'],sourceSHA256=w['sourceSHA256'],
   base=n,kind='matched',stages=len(V[1]),extraStages=add,deltaByHeight=list(map(str,d)),R=list(map(str,poly(V))),**store(V))
 print('base',len(base),'matched',len(T)-len(base))
 gzwrite(BASE/'tableaux.json.gz',T)
 # Reuse independently certified existing references for nine previous equations.
 prior=BASE.parent/'near-order-finite'
 if not (prior/'models.json').exists():prior=REPO/'erk-near-order-finite-precision-pareto'
 pm=json.loads((prior/'models.json').read_text());pr=gzread(prior/'truth.json.gz')
 A=REPO/'erk-accuracy-measures-application-atlas/catalog.json';B=REPO/'erk-accuracy-measures-gap-holdout/catalog.json';C=REPO/'erk4-independent-signed-residual-holdout/catalog.json'
 cat=json.loads(A.read_text())+json.loads(B.read_text())+json.loads(C.read_text())
 ids=['ou-second-moment','thermal-nosé-hoover','resonant-three-wave-envelope','separate-field-dc-machine','capacity-competition','coupled-modal-beam',
      'allen-cahn-periodic','cattaneo-thermal-flux-memory','primal-dual-constraint-flow','giesekus-tensor-shear','noncommuting-linear-time','toda-open-four']
 reuse={};models=[];rng=random.Random(7112026)
 for i,n in enumerate(ids):
  z=next((x.copy()for x in pm if x['id']==n),None)
  if z is not None:
   old=z['frozenStates'];choose=[0,2,4,6];z['frozenStates']=[old[j]for j in choose]
   U=next(x for x in pr if x['id']==n);v=[]
   for q in U['references']:
    if q['state']in choose:v.append(dict(q,state=choose.index(q['state']),sourceState=q['state']))
   reuse[n]={'id':n,'references':v,'source':'previous certified near-order precision packet','sourceSHA256':sha(prior/'truth.json.gz')}
  else:
   z=next(x.copy()for x in cat if x['id']==n)
   if n=='noncommuting-linear-time':
    import re
    z['variables'].append('tau');z['equations']=[re.sub(r'\bt\b','tau',x)for x in z['equations']]+['1']
    z['aux']=[[k,re.sub(r'\bt\b','tau',x)]for k,x in z['aux']];z['x0'].append('1/2');z['augmentedClock']=True
   x=[Q(round(Q(a)*512),512)for a in z['x0']]
   z['frozenStates']=[[str(a+Q(rng.randrange(-48,49),512))for a in x]for j in range(4)]
   z['hs']=list(map(str,(Q(z['h'])/2,Q(z['h'])/16,Q(z['h'])/128)))
  z['index']=i;z['selection']='discovery'if i<6 else 'holdout';z['physicalDimension']=len(z['variables'])-int(z.get('augmentedClock',False))
  models.append(z)
 dump(BASE/'models.json',models);gzwrite(BASE/'reused-truth.json.gz',reuse)
 D=dict(orders=[7,8,9,10,11],methods=list(T),baseMethods=list(base),
  models=ids,discovery=ids[:6],holdout=ids[6:],states=4,stepDesign='three existing dyadic scales, four exact dyadic state nodes',
  target='P_(p+1), full polynomial 1+z+...+z^(p+1)/(p+1)!; nonlinear principal residuals unchanged by correcting tree height >p.',
  naturalPair=['ERK11-signed25','ERK11-weighted23'],
  arithmetic='Mathematical exact-intended local maps at high precision; actual independent rounded storage + separate ordered RNE MPFR at q24,53,113, broad exponent. No cost or implementation equivalence.',
  trueReference='reuse 108 previously certified exact state/step endpoints, generate 36 new heldout certs; exact augmented-clock model excludes clock in reported physical error',
  primary='No-fit signed principal and two-grade contraction, relative max vs conventional norms; paired method-family/domain weighting; equal R panels and uncorrected controls; natural p11 corroboration.',
  scope='Fixed-step local only; dependent extrapolation controls/research construction variants not new independent families; no new smooth census count.')
 dump(BASE/'design.json',D)
 paths=['design.json','models.json','tableaux.json.gz','reused-truth.json.gz'];(BASE/'DESIGN.sha256').write_text(''.join(sha(BASE/n)+'  '+n+'\n'for n in paths))
 print('tables frozen; reused refs',sum(len(z['references'])for z in reuse.values()))
if __name__=='__main__':main()
