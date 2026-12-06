"""A tiny extra scalar-chain residual does not predict finite-step error.

This is a deliberately perturbed Hairer-family control, NOT another
independent formula pedigree or additional problem. Only the one frozen SPD
mechanism is rerun for deterministic reproduction of the diagnostic.
"""
from reconstruct import *
import importlib.util
from core import gzread
import experiment as E
from algebra import roundT
def module(name,fn):
 p=Path(__import__('feagin').__file__).parent/fn
 s=importlib.util.spec_from_file_location(name,p);m=importlib.util.module_from_spec(s);s.loader.exec_module(m);return m
if __name__=='__main__':
 ap=argparse.ArgumentParser();ap.add_argument('--prior',type=Path,required=True);a=ap.parse_args();P=a.prior.resolve()
 sys.path.append(str(P))
 from models import Program,mats,matmul,diag,trans,sympack
 from jets import tay,diffs,rho,wt
 from sample import run,rmserr
 for n in ('Program','mats','matmul','diag','trans','sympack','tay','diffs','rho','wt','run','rmserr'):setattr(E,n,locals()[n])
 k='Hairer10-nearby';D,R,M=rec(k,json.load(open('source-decimals.json'))[k],False,preserve_chain=False)
 C=module('symmetry','symmetry-certificate.py').check(D,M,False)
 S=module('ip','interval-profile.py').profile(D);assert S['linearOrder']==10
 E.D={k:D};ctx.prec=448
 r,t=load(D);V={q:roundT(r,t,q)for q in (11,24,53)}
 T={k:(E.ball_table(r,t),roundT(r,t,320),V,{q:E.rational_ball_table(v)for q,v in V.items()})}
 m=next(z for z in json.load(open(P/'models.json'))if z['id']=='spd-affine-geodesic')
 Rf={ (v['state'],v['step']):v for z in gzread(P/'references.json.gz')if z['id']==m['id']for v in z['references']}
 O,P0=E.process(m,T,{k:S},Rf)
 X={(v['state'],v['step']):v['truncation']for v in O['observations']}
 rows=[]
 for p in P0['states']:
  i=p['state']
  for j,v in enumerate(p['predictions'][k]):rows.append([i,j,v['principal'],v['twoGrade'],X[i,j]])
 # Inspect exact next chain residual from the same exact algebraic R.
 rr=[tuple(map(Q,x))for x in S['R']]
 a11=r.sub(r.scale(rr[11],math.factorial(11)),r.one)
 a12=r.sub(r.scale(rr[12],math.factorial(12)),r.one)
 basis=r.arb_basis()
 R11=float(r.evaluate(a11,basis).mid());R12=float(r.evaluate(a12,basis).mid())
 assert R11!=0 and R12!=0
 result={'scope':'Initial rational-free-coefficient exact ordinary-order-ten Hairer-family control. Intentionally tiny nonzero grade-eleven scalar chain residual. Not a separate pedigree and superseded as primary benchmark by exact chain-constrained variant.',
  'initialFreeParameters':R,'exactShortCertificate':C,'firstChainRelative':R11,'secondChainRelative':R12,
  'equalMagnitudeLinearZ':abs(12*R11/R12),'SPDrowsColumns':['state','step','principalError','twoGradeError','actualTruncation'],'SPDrows':rows,
  'maxLog2ActualOverPrincipal':max(math.log2(x[4]/x[2])for x in rows)}
 dump('near-chain-sensitivity.json',result)
 print('chain crossover |z|',result['equalMagnitudeLinearZ'],'max log2 actual/principal',result['maxLog2ActualOverPrincipal'])
