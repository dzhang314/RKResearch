"""Exact grade<=3 binary conversion descriptors and timing of score construction."""
from core import *
from prepare import static,PREC
import time,statistics,platform
def low_weights(T):
 A,b=T;c=[sum(r)for r in A];v=[sum(a*x for a,x in zip(r,c))for r in A]
 return [sum(b),sum(a*x for a,x in zip(b,c)),sum(a*x*x for a,x in zip(b,c)),sum(a*x for a,x in zip(b,v))]
def leakage(T,q):
 w=low_weights(roundT(T,q));u=Q(1,2**q)
 d=[[w[0]-1],[w[1]-Q(1,2)],[(w[2]-Q(1,3))/2,w[3]-Q(1,6)]]
 d=[[v/u for v in r]for r in d];k=next(n for n,r in enumerate(d,1)if any(r));return k,max(map(abs,d[k-1])),d
def classic_binary_identity(T):
    # All-format proof in README; exact q=2..113 independent direct replay.
    out=[]
    for q in range(2,114):
        u=Q(1,2**q);sg=Q((-1)**q);delta=sg*u/6
        with G.context(precision=q):r=Q(G.mpfr(Q(1,3)))
        assert r==Q(1,3)+delta
        k,m,d=leakage(load(T['classical']),q)
        assert k==1 and m==Q(1,2) and d[0]==[sg/2]
        k,m,d=leakage(load(T['three-eighths']),q)
        assert k==3 and m==Q(1,48)+(u/96 if q%2 else 0)
        assert d[:2]==[[0],[0]] and d[2]==[Q(3,8)*delta*(r-Q(2,3))/u,delta/(8*u)]
        out.append(q)
    return {'precisionRange':[min(out),max(out)],'exactChecks':2*len(out),
      'classicalLeadingGrade':1,'classicalMagnitude':'1/2',
      'threeEighthsLeadingGrade':3,'threeEighthsEvenMagnitude':'1/48',
      'threeEighthsOddMagnitude':'1/48 + 2^(-q)/96'}
def bench(fun,N=9):
 V=[];ans=None
 for _ in range(N):
  st=time.perf_counter_ns();ans=fun();V.append(time.perf_counter_ns()-st)
 return statistics.median(V)/1e3,ans
def main():
 T=gzread(BASE/'tableaux.json.gz');S=gzread(BASE/'scores.json.gz')
 checks=0;F=Counter();data={}
 for k,z in T.items():
  p=z['p'];tab=load(z);s=S[k];N=p+1
  r=list(map(Q,s['principalRelative']));e=list(map(Q,s['principalConventional']))
  assert low_weights(tab)==[Q(1),Q(1,2),Q(1,3),Q(1,6)]
  for q in PREC:
   v,D,L=leakage(tab,q);f=s['format'][str(q)]
   # Exact agreement across direct formulas and generic tree recurrence.
   assert v==f['leadingGrade']and str(D)==f['leadingMagnitude'] and [list(map(str,row))for row in L]==f['leakageThroughThree']
   F[str(q),v]+=1;checks+=1
  tW,W=bench(lambda:weights(tab,N));assert W[-1]==[Q(1,fac(t))+x*sym(t)for t,x in zip(trees(N),e)]
  tR,_=bench(lambda:max(map(abs,r)),31)
  factors=[fac(t)*sym(t)for t in trees(N)]
  tC,_=bench(lambda:sum((a/f)**2 for a,f in zip(r,factors)),31)
  tL,_=bench(lambda:leakage(tab,53),21)
  V=roundT(tab,53);tK,_=bench(lambda:static(V),21)
  tP,_=bench(lambda:poly(tab),13)
  data[k]={'p':p,'group':z['group'],'stages':len(tab[1]),'nonzeroA':sum(bool(a)for v in tab[0]for a in v),
    'principalTrees':len(trees(N)),'treesComputed':sum(len(trees(j))for j in range(1,N+1)),
    'relativeTextBytes':sum(len(str(x))for x in r),'conventionalTextBytes':sum(len(str(x))for x in e),
    'microseconds':{'exactWeightProfileThroughPrincipal':tW,'relativeMaximumFromProfile':tR,
       'conventionalL2SquaredFromRelativeProfile':tC,'directBinaryLeakageOnePrecisionIncludingRounding':tL,
       'staticArithmeticFromRoundedTableau':tK,'linearPolynomial':tP}}
 R={}
 for p in range(4,9):
  V=[z for z in data.values()if z['p']==p];ks=list(V[0]['microseconds'])
  R[str(p)]={'methods':len(V),'principalTrees':len(trees(p+1)),
   'medianMicroseconds':{k:statistics.median(z['microseconds'][k]for z in V)for k in ks},
   'medianRelativeBytes':statistics.median(z['relativeTextBytes']for z in V),
   'medianConventionalBytes':statistics.median(z['conventionalTextBytes']for z in V)}
 counts=[{'precision':int(q),'leadingGrade':g,'tableaux':n}for (q,g),n in sorted(F.items())]
 U={'canonicalBinaryIdentity':classic_binary_identity(T),'exactLeakageChecks':checks,'roundedGradeCounts':counts,'treeCounts':{str(p):{'principal':len(trees(p+1)),'throughPrincipal':sum(len(trees(j))for j in range(1,p+2))}for p in range(4,9)}}
 dump(BASE/'complexity.json',U);print(U,flush=True)
 dump(BASE/'overhead-timing.json',{'platform':platform.platform(),'python':platform.python_version(),
  'note':'Illustrative process wall-clock microseconds, warmed rooted-tree cache, no compilation or platform performance claim; timings need not replay byte-identically.',
  'mediansByOrder':R,'methods':data});print(R,flush=True)
if __name__=='__main__':main()
