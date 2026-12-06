"""Exact grade/roundoff-power regression and finite realized-phase survey.
Coefficient-only, never arithmetic rounding of an RK evaluation.
"""
from core import Q,G,weights,roundT,load as load_r,gzread,dump,trees,fac
from algebra import load
from collections import Counter
import json,math,argparse
from pathlib import Path

def dot(a,b):return sum((x*y for x,y in zip(a,b)),Q(0))
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def scale(a,z):return tuple(x*z for x in a)
def mv(A,x):return tuple(dot(r,x)for r in A)
def binade(a):
 a=abs(Q(a));e=int(a.numerator).bit_length()-int(a.denominator).bit_length();return e if Q(2)**e<=a else e-1
def spec(a):
 a=Q(a);d=int(a.denominator);v=(d&-d).bit_length()-1
 return binade(a),v,d>>v
def phase_delta(a,q):
 if not a:return Q(0)
 e,v,d=spec(a);assert q>=e+v+1
 if d==1:return Q(0)
 r=(abs(int(a.numerator))*pow(2,q-e-v-1,d))%d
 z=r-d if 2*r>d else r
 return -(1 if a>0 else -1)*Q(z,d)*Q(2)**(e+1)

def polynomials(T,q):
 A,b=T;R=roundT(T,q);u=Q(2)**(-q)
 E=tuple(scale(sub(a0,a),1/u)for a0,a in zip(R[0],A));e=scale(sub(R[1],b),1/u)
 for a0,row in zip(A,E):
  for a,x in zip(a0,row):
   if a and q>=sum(spec(a)[:2])+1:assert x==phase_delta(a,q)
 for a,x in zip(b,e):
  if a and q>=sum(spec(a)[:2])+1:assert x==phase_delta(a,q)
 c=tuple(map(sum,A));d=tuple(map(sum,E))
 y=mv(A,c);z=add(mv(A,d),mv(E,c));w=mv(E,d)
 cc=tuple(x*x for x in c);cd=tuple(2*x*y for x,y in zip(c,d));dd=tuple(x*x for x in d)
 P=[(sum(e),),
  (dot(e,c)+dot(b,d),dot(e,d)),
  (dot(e,y)+dot(b,z),dot(e,z)+dot(b,w),dot(e,w)),
  (dot(e,cc)+dot(b,cd),dot(e,cd)+dot(b,dd),dot(e,dd))]
 # Independent exact evaluation in rooted trees.
 old=weights(T,3);new=weights(R,3)
 # Core inventory grade3: bush then chain, identify explicitly.
 direct=[new[0][0]-old[0][0],new[1][0]-old[1][0],
         new[2][trees(3).index((((),),))]-old[2][trees(3).index((((),),))],
         new[2][trees(3).index(((),()))]-old[2][trees(3).index(((),()))]]
 assert [sum(c*u**i for i,c in enumerate(p,1))for p in P]==direct
 return P,direct

def witness():
 t=Q(1,3);A=((),(t,),(t,Q(0)),(Q(6),Q(0),Q(0)),(Q(3,2),Q(0),Q(0),Q(0)))
 b=(-8*t,8*t,t,-t,Q(1));T=A,b
 assert weights(T,2)==[[Q(1)],[Q(1,2)]]
 assert mv(A,tuple(map(sum,A)))==(Q(0),)*5
 checked=[]
 for q in range(2,129):
  P,d=polynomials(T,q);u=Q(2)**(-q);e=roundT(T,q)[0][1][0]-t
  assert abs(e)==u/6
  assert d[0]==d[2]==0
  assert d[1]==9*e*e==u*u/4
  assert d[3]==-33*e+9*e*e+9*e**3
  assert not P[1][0] and P[1][1] and P[3][0]
  if q in (2,3,11,24,53,113,128):checked.append({'q':q,'e':str(e),'grade2':str(d[1]),'grade3Bush':str(d[3]),'uCoefficients':[list(map(str,p))for p in P]})
 return {'exactOrder':2,'allQChecked':[2,128],'leadingPairs':[[2,2],[3,1]],'crossingBeta':1,'examples':checked}

def survey(T):
 a=[];n=Counter();ex=[];s0=max((sum(spec(v)[:2])+1 for row in T[0]+(T[1],)for v in row if v),default=2)
 for q in range(4,114):
  P,d=polynomials(T,q);grade=(1,2,3,3)
  k=[next((j for j,z in enumerate(p,1)if z),None)for p in P]
  pairs=sorted(set((g,j)for g,j in zip(grade,k)if j is not None))
  first=next((x for x in pairs),None)
  actual=min([g for g,x in zip(grade,d)if x],default=None)
  delayed=bool(first and first[1]>1 and any(g>first[0] and k<first[1]for g,k in pairs))
  if delayed:ex.append({'q':q,'pairs':pairs,'actualGrade':actual})
  n['eventualEligible']+=q>=s0
  n['lowerGradeHigherValuation']+=delayed
  n['firstGradeQuadraticOrHigher']+=bool(first and first[1]>1)
  n['isolatedZeroAtFirstGrade']+=bool(first and first[0]!=actual)
  n['allPolynomialDefectsZeroThrough3']+=not pairs
  n['cases']+=1
  a.append(f"q{q}: "+str(pairs))
 return {'threshold':max(2,s0),'counts':dict(n),'examples':ex[:8],'distinctGradeValuationSets':sorted(set(x.split(': ',1)[1]for x in a))}

if __name__=='__main__':
 ap=argparse.ArgumentParser();ap.add_argument('--prior',type=Path,required=True);args=ap.parse_args()
 W=witness();D=json.load(open('external-tables.json'));data={}
 for k,z in D.items():
  r,T=load(z)
  if r.d==1:data[k]=((tuple(tuple(x[0]for x in row)for row in T[0])),tuple(x[0]for x in T[1]))
 B=gzread(args.prior/'tableaux.json.gz')
 for k,z in B.items():
  if z['group']=='published':assert k not in data;data[k]=load_r(z)
 L={k:survey(T)for k,T in sorted(data.items())}
 total=sum((Counter(z['counts'])for z in L.values()),Counter())
 dump('grade-power-regression.json',{'witness':W,'survey':{'methods':len(L),'precisions':[4,113],'totals':dict(total),'byMethod':L,'scope':'Finite observed precision phases only; no exhaustive period claim. Only rational published output tableaux; no synthetic controls counted.'}})
 print('survey',len(L),total,flush=True)
 for k,z in L.items():
  if z['counts']['lowerGradeHigherValuation']:print(k,z['examples'])
