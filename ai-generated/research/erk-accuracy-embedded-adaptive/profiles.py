"""Exact pair verification, principal norms, and stable zero-estimator certificate."""
from core import *
import sympy as S
def norm(tabs,p):
 W=weights(tabs,p+1);count=0
 for n,row in enumerate(W[:p],1):
  assert all(fac(t)*w==1 for t,w in zip(trees(n),row)),n;count+=len(row)
 r=[fac(t)*w-1 for t,w in zip(trees(p+1),W[p])]
 assert any(r)
 e=[x/(fac(t)*sym(t))for x,t in zip(r,trees(p+1))]
 ci=next(i for i,t in enumerate(trees(p+1))if height(t)==p+1)
 return {'orderConditions':count,'principalNonzero':sum(bool(x)for x in r),'relativeMax':float(max(map(abs,r))),
      'relativeL2':math.sqrt(float(sum(x*x for x in r))),'conventionalL1':float(sum(map(abs,e))),
      'conventionalL2':math.sqrt(float(sum(x*x for x in e))),'conventionalMax':float(max(map(abs,e))),
      'chainRelative':str(r[ci]),'principalRelative':list(map(str,r))},W
def horner(c,z):return sum(a*z**i for i,a in enumerate(c))
def imul(a,b):
 v=[x*y for x in a for y in b];return min(v),max(v)
def eval_range(c,z):
 a=(Q(0),Q(0))
 for d in reversed(c):a=tuple(i+d for i in imul(a,z))
 return a
def exp_positive(x,n=40):
 assert x>=0 and x<n+2
 t=Q(1);s=t
 for j in range(1,n+1):t=t*x/j;s+=t
 tail=t*x/(n+1)/(1-x/(n+2))
 return s,s+tail
def exp_neg_range(z):
 a,b=z;assert a<b<0
 l,u=exp_positive(-a);ll,uu=exp_positive(-b)
 return 1/u,1/ll
def main():
 T=json.loads((BASE/'tableaux.json').read_text());O={};x=S.symbols('z');N=0
 for n,z in T.items():
  A,b=load(z);l=tuple(map(Q,z['low']));d=tuple(a-c for a,c in zip(b,l));p=z['p']
  assert sum(d)==0
  h=(A,b);g=(A,l);a,wh=norm(h,p);u,wl=norm(g,p-1);N+=a['orderConditions']+u['orderConditions']
  # Exact shared-stage difference at p (leading estimator grade).
  for t,w,v in zip(trees(p),wh[p-1],wl[-1]):assert w-v==(1-fac(t)*v)/fac(t)
  R=poly(h);L=poly(g);diff=tuple(a0-b0 for a0,b0 in zip(R+(Q(0),)*max(0,len(L)-len(R)),L+(Q(0),)*max(0,len(R)-len(L))))
  P=S.factor(sum(S.Rational(str(a0))*x**i for i,a0 in enumerate(diff)))
  leaks={}
  for q in (11,24,53,113):
   with G.context(precision=q):
    D=tuple(Q(G.mpfr(a0))for a0 in d);Aq=roundT(h,q)[0]
   # Centered representation is exact same d at rational precision; at
   # stored precision it replaces its first coefficient by negative tail sum.
   C=(-sum(D[1:]),)+D[1:]
   def first(D):
    w=weights((Aq,D),p);return next((j for j,row in enumerate(w,1)if any(row)),None)
   leaks[str(q)]={'directConsistencyLeakage':str(sum(D)),'centeredConsistencyLeakage':str(sum(C)),
                   'directFirstNonzeroGrade':first(D),'centeredFirstNonzeroGrade':first(C)}
  O[n]={'high':a,'low':u,'Rhigh':list(map(str,R)),'Rlow':list(map(str,L)),'differenceFactor':str(P),'differenceWeights':list(map(str,d)),
     'effectiveAcceptedStages':len(b)-int(z['FSAL']),'roundingLeakage':leaks}
  print(n,'order checks',a['orderConditions'],u['orderConditions'],'FSAL',z['FSAL'],'diff',P,flush=True)
 z=O['Fehlberg 87'];R=list(map(Q,z['Rhigh']))
 f=(-36936,408,-4162,-390,325)
 interval=(Q(-3955092,10**6),Q(-3955091,10**6));a,b=interval
 assert horner(f,a)*horner(f,b)<0
 Ri=eval_range(R,interval);Ei=exp_neg_range(interval)
 assert 0<Ri[0]<=Ri[1]<1
 assert Ri[0]-Ei[1]>Q(13,1000)
 assert Ri[1]-Ei[0]<Q(15,1000)
 # IVT gives exact root. Sign bounds and no nonexact transcendental assumptions.
 cert={'rootInterval':list(map(str,interval)),'quarticCoefficients':list(f),'endpointSigns':[str(horner(f,a)),str(horner(f,b))],
       'Rrange':list(map(str,Ri)),'exponentialRange':list(map(str,Ei)),
       'absoluteDefectInterval':list(map(str,(Ri[0]-Ei[1],Ri[1]-Ei[0]))),
       'approximateDefectInterval':[float(Ri[0]-Ei[1]),float(Ri[1]-Ei[0])],
       'statement':'An exact root exists in the negative real interval with |Rhigh|<1, identical high/low map, absolute true LTE >0.013.'}
 r=horner(R,a);ell=horner(list(map(Q,z['Rlow'])),a)
 En=exp_positive(-a);err=(r-1/En[0],r-1/En[1]);assert Q(0)<r<1 and Q(0)<ell<1
 assert abs(r-ell)<Q(1,2**24) and err[0]>Q(13,1000)
 cert['rationalFalseAcceptance']={'z':str(a),'estimator':str(abs(r-ell)),'estimatorFloat':float(abs(r-ell)),
     'threshold':'1/16777216','highR':str(r),'lowR':str(ell),
     'trueHighDefectInterval':list(map(str,err)),'trueHighDefectFloats':list(map(float,err))}
 dump(BASE/'profiles.json',O);dump(BASE/'zero-estimator-certificate.json',cert);print('total verified lower conditions',N,'defect interval',cert['approximateDefectInterval'])
if __name__=='__main__':main()
