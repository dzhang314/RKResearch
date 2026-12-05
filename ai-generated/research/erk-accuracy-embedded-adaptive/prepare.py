"""Frozen embedded-pair and benign model inventory. Replay uses frozen JSON."""
from core import *
import re,random
def main():
 src=REPO/'erk-accuracy-measures-high-order-trajectory/published-tableaux.json'
 P=json.loads(src.read_text())
 # Lower weights transcribed from primary implementation data; all orders replayed.
 rows=[
  ('Cash-Karp 54','CK5',['2825/27648','0','18575/48384','13525/55296','277/14336','1/4'],5,
   'https://raw.githubusercontent.com/boostorg/odeint/master/include/boost/numeric/odeint/stepper/runge_kutta_cash_karp54.hpp'),
  ('Dormand-Prince 54','DP5',['5179/57600','0','7571/16695','393/640','-92097/339200','187/2100','1/40'],5,
   'https://raw.githubusercontent.com/boostorg/odeint/master/include/boost/numeric/odeint/stepper/runge_kutta_dopri5.hpp'),
  ('Fehlberg 54','Fehlberg45',['25/216','0','1408/2565','2197/4104','-1/5','0'],5,
   'https://netlib.org/ode/rkf45.f'),
 ]
 for n,k,l,p in [('Dormand-Prince 65','rkdp65','rkdp65.other',6),('Verner 65','rkv65','rkv65.other',6),('DVERK 65','dverk65','dverk65.other',6),
                 ('Fehlberg 87','RKF78-8','RKF78-7',8),('Verner 87','rkv78.other','rkv78',8)]:
  assert load(P[k])[0]==load(P[l])[0]
  rows.append((n,k,P[l]['b'],p,'paired outputs from prior exact-formula inventory'))
 T={}
 for n,k,l,p,source in rows:
  A,b=load(P[k]);low=tuple(map(Q,l));assert len(low)==len(b)
  fsal=b[-1]==0 and A[-1]==b[:-1]
  T[n]=dict(p=p,q=p-1,stages=len(b),FSAL=fsal,pedigree=n,low=list(map(str,low)),source=source,
      basePacket=src.parent.name,baseKey=k,baseSHA256=sha(src),**store((A,b)))
 dump(BASE/'tableaux.json',T)
 inputs=[('erk-accuracy-measures-application-atlas','catalog.json'),('erk-accuracy-measures-gap-holdout','catalog.json'),('erk4-independent-signed-residual-holdout','catalog.json')]
 models={}
 for packet,fn in inputs:
  f=REPO/packet/fn
  for m in json.loads(f.read_text()):models[m['id']]=dict(m,sourceCatalogueSHA256=sha(f),sourcePacket=packet)
 ids=['ou-second-moment','coupled-modal-beam','separate-field-dc-machine','capacity-competition','resonant-three-wave-envelope','rosenbrock-gradient',
      'noncommuting-linear-time','cattaneo-thermal-flux-memory','becker-doering-closed','cahn-hilliard-periodic','toda-open-four','brockett-double-bracket']
 out=[];rng=random.Random(54872026)
 for i,n in enumerate(ids):
  z=models[n].copy()
  if n=='noncommuting-linear-time':
   z['variables']=z['variables']+['tau'];z['equations']=[re.sub(r'\bt\b','tau',a)for a in z['equations']]+['1']
   z['aux']=[[k,re.sub(r'\bt\b','tau',a)]for k,a in z['aux']];z['x0']=z['x0']+['1/2'];z['augmentedClock']=True
  z['index']=i;z['selection']='discovery'if i<6 else 'holdout';z['physicalDimension']=len(z['variables'])-int(z.get('augmentedClock',False))
  x=[Q(round(Q(a)*512),512)for a in z['x0']]
  z['frozenStates']=[list(map(str,x)),[str(a+Q(rng.randrange(-24,25),512))for a in x]]
  H=Q(z['h']);z['T']=str(8*H);z['initialH']=str(2*H);z['localHs']=list(map(str,(2*H,H/4,H/32,H/256)))
  out.append(z)
 dump(BASE/'models.json',out)
 config=dict(methods=list(T),models=ids,discovery=ids[:6],holdout=ids[6:],precisionToleranceExponents={'24':[12,20,28,36],'53':[12,20,28,36,44,52],'113':[12,20,28,36,44,52]},
       localPrecisions=[11,24,53,113],stepExperiments='four local h, two exact dyadic starting nodes and independent certified Taylor references',
       estimatorVariants=['direct','centered'],additionalLocalEstimators=['separateIncrement','separateState'],
       estimatorConvention='difference weights d=b-low stored independently; centered=sum_{j>1}d_j(f_j-f_1), mathematically exact identity because sum d=0.',
       controller='RMS physical absolute errors in frozen dimensionless coordinates. I controller exponent 1/p, safety 0.9, factors [1/5,5], dyadic integer-grid quantization (T/2^20); no dense output; reject if estimate > tolerance, includes RHS evaluations for rejected steps. Reuse first derivative on rejected same-state attempts; FSAL only when exact rounded row/output identity.',
       adaptiveStarts=1,maxRHS=4096,background='All ODE formulations already catalogued; no new structural census count. No tuning to holdout. Scope local+finite horizon adaptive trials, not a universal adaptive-method ranking.')
 dump(BASE/'design.json',config)
 (BASE/'DESIGN.sha256').write_text(''.join(sha(BASE/n)+'  '+n+'\n'for n in ('tableaux.json','models.json','design.json')))
 print('frozen',len(T),'pairs',len(out),'models')
if __name__=='__main__':main()
