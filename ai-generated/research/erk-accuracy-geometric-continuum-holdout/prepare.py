"""Freeze exact method inventory, principal scores and precision descriptors before solving."""
from core import *
from primary_tables import fehlberg67,huta_penjak,fails
import argparse,importlib.util,time
PREC=(11,24,53)
def readmodule(path,name):
 s=importlib.util.spec_from_file_location(name,path);m=importlib.util.module_from_spec(s);s.loader.exec_module(m);return m
def pw2(x):
 n=abs(int(x.numerator));d=int(x.denominator)
 return n and n&(n-1)==0 and d&(d-1)==0
def static(T):
 A,b=T;B=[x for x in b if x];m=Q(0);pr=Q(0)
 for i,x in enumerate(B):
  pr+=x
  if i:m+=pr*pr
  if not pw2(x):m+=x*x
 st=sum(x*x for r,x in zip(A,b)if any(r));store=sum(x*x for x in b)
 P=[]
 for r in A:P.append(1+sum(abs(a)*v for a,v in zip(r,P)))
 return {'outputEnergySquared':str(m),'stageEnergySquared':str(st),'storeEnergySquared':str(store),
         'K0':math.sqrt(float(m+st+store)),'sumB':float(sum(map(abs,b))),
         'maxA':float(max([Q(0)]+[abs(x)for r in A for x in r])),
         'pathUnitMajorant':float(sum(abs(x)*v for x,v in zip(b,P))),
         'activeStages':1+max(i for i,x in enumerate(b)if x)}
def build(source):
 source=Path(source);T={};inputs={}
 def add(k,tab,p,f,group,src):
  assert k not in T
  A,b=tuple(tuple(Q(str(x))for x in r)for r in tab[0]),tuple(Q(str(x))for x in tab[1]);assert len(A)==len(b)and all(len(r)==i for i,r in enumerate(A))
  T[k]={'p':p,'family':f,'group':group,'source':src,**store((A,b))}
 def file(p):
  inputs[str(p.relative_to(source))]=sha(p);return p
 d=source/'erk-accuracy-measures-high-order-trajectory'
 B=readmodule(file(d/'tables.py'),'prior_tables');file(d/'published-tableaux.json')
 for k,m in B.load().items():
  f=m['family']
  # Conservative broad-pedigree grouping when an author's constructions overlap.
  if f.startswith('Fehlberg'):f='Fehlberg classical pairs'
  elif f.startswith('Verner'):f='Verner classical pairs'
  elif f.startswith('Dormand-Prince'):f='Dormand-Prince'
  elif f.startswith('Butcher RK'):f='Butcher historical'
  add(k,m['tab'],m['p'],f,m['group'],'prior high-order trajectory packet')
 p4=gzread(file(source/'erk-accuracy-derivative-minimax-envelope/panels.json.gz'))['p4-optima']['tables']
 for k,z in p4.items():add(k,load(z),4,'four-stage order-four family','p4-optima','prior certified rational reconstruction of p4 optimizers; classical/3/8 exact')
 for k,p,t in zip(('Fehlberg 6(7) primary','Fehlberg 6(7) high'),(6,7),fehlberg67()):
  add(k,t,p,'Fehlberg classical pairs','published','NASA TR R-287 (1968), Table VIII p.49: https://ntrs.nasa.gov/api/citations/19680027281/downloads/19680027281.pdf')
 add('Huta-Penjak printed order5 audit',huta_penjak(),5,'Huta-Penjak 1984','source-audit control','Equation (14) p.421, 10.21136/AM.1984.104115; as printed fails order6')
 f=file(source/'erk-seven-factorial/check.py');R=readmodule(f,'r7');add('RKResearch minimal-seven',(R.A,R.b),7,'factorial-localized seven','research','erk-seven-factorial (exact rational nine stages)')
 for k,sub,fam in [('RKResearch minimal-eight dispersed','erk-eight-dispersed','dispersed grade-eight'),('RKResearch minimal-eight rank3','erk-eight-rank3-four','rank3 four-tap grade-eight')]:
  f=file(source/sub/'tableau.json');add(k,load(json.loads(f.read_text())),8,fam,'research',sub)
 return T,inputs

def profile(z):
 T=load(z);p=z['p'];W=weights(T,p+2);rall=[]
 for n,r in enumerate(W,1):
  rel=[fac(t)*w-1 for t,w in zip(trees(n),r)]
  if n<=p:assert not any(rel)
  if n==p+1:assert any(rel)
  rall.append(rel)
 n=p+1;r=rall[p];e=[x/(fac(t)*sym(t))for x,t in zip(r,trees(n))]
 e2=[x/(fac(t)*sym(t))for x,t in zip(rall[p+1],trees(n+1))]
 def norm(x):
  return {'L1':float(sum(map(abs,x))),'L2':math.sqrt(float(sum(a*a for a in x))),'Linf':float(max(map(abs,x)))}
 R=poly(T);ell=next(j-1 for j in range(1,len(R)+1)if (R[j]if j<len(R)else 0)*math.factorial(j)!=1)
 first=(R[ell+1] if ell+1<len(R)else 0)*math.factorial(ell+1)-1
 obj={'order':p,'family':z['family'],'group':z['group'],'stages':len(T[1]),'R':list(map(str,R)),
      'linearOrder':ell,'firstChainRelative':str(first),'principalRelative':list(map(str,r)),
      'principalConventional':list(map(str,e)),'nextConventional':list(map(str,e2)),
      'relativeNorms':norm(r),'conventionalNorms':norm(e),
      'exactOrdersVerified':sum(len(row)for row in W[:p]),'nonzeroPrincipal':sum(bool(x)for x in e),
      'nonzeroNext':sum(bool(x)for x in e2),'format':{},'static':static(T)}
 for q in PREC:
  V=roundT(T,q);w=weights(V,3);u=Q(1,2**q)
  d=[[(a-b)/(u*sym(t))for a,b,t in zip(row,W[n-1],trees(n))]for n,row in enumerate(w,1)]
  k=next((n for n,row in enumerate(d,1)if any(row)),None);assert k is not None and k<=3
  obj['format'][str(q)]={'leadingGrade':k,'leadingMagnitude':str(max(map(abs,d[k-1]))),'leakageThroughThree':[list(map(str,row))for row in d],
      **static(V)}
 return obj

def main():
 a=argparse.ArgumentParser();a.add_argument('--source',default=str(REPO));q=a.parse_args()
 T,inputs=build(q.source);S={k:profile(v)for k,v in T.items()}
 gzwrite(BASE/'tableaux.json.gz',T);gzwrite(BASE/'scores.json.gz',S);dump(BASE/'source-hashes.json',inputs)
 D={'mechanisms':len(json.loads((BASE/'models.json').read_text())),'statesPerMechanism':6,'stepDivisors':[1,4,16],
    'formats':list(PREC),'tableaux':len(T),'byOrder':dict(Counter(z['p']for z in T.values())),
    'groups':dict(Counter(z['group']for z in T.values())),
    'methods':list(T),'fixedOutcomes':['truncation exact intended','coefficient leakage','input rounding','full RNE increment arithmetic','oracle RHS RNE increment arithmetic','total increment error'],
    'comparisons':'No-fit paired same-order, equal mechanism (with domain nesting), equal independent broad pedigree, same-step/state/format. Published-only primary; p4 family and research/extrapolation/source-audit controls separate. Exact coefficient grade≤3. Signed principal and next-grade contraction computed per state.',
    'scope':'Five new independent formulation mechanisms, six exact initial states per mechanism (not separate ODE counts), fixed rational states, dyadic step size. Autonomous one-step errors only; no long-time/invariant winner claim.'}
 dump(BASE/'design.json',D)
 (BASE/'DESIGN.sha256').write_text(''.join(sha(BASE/n)+'  '+n+'\n'for n in ('models.json','tableaux.json.gz','scores.json.gz','design.json','source-hashes.json')))
 print(D['tableaux'],D['byOrder'],D['groups'],flush=True)
if __name__=='__main__':main()
