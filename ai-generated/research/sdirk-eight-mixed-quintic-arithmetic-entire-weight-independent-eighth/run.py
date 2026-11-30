from parent import *
from field import Field
from local import Graph,audit
from entire_receipts import keep,finish
from collections import Counter
def fiber(h,AA,BB,direct):
 F=Field(h,p);A,B=[F.fourth(w) for w in (AA,BB)];g,x,y=A.xgcd(B);assert A*x+B*y==g;ff=g.factor()[1];assert len(ff)==1;q,e=ff[0];assert q.degree()==1 and e in (1,2) and g==q**e;F.note(q[1]);s=-q[0]/q[1];assert A(s).is_zero() and B(s).is_zero();F.count('simple fourth' if e==1 else 'double fourth')
 G=Graph(F,s,direct);Q=G.quad();assert Q.degree()==2;Q=Q.monic();yy=sorted([-q[0]/q[1] for q,m in Q.factor()[1] if (q.degree(),m)==(1,1)],key=lambda a:tuple(map(int,a.to_list())));assert len(yy)==2 and all(Q(y).is_zero() for y in yy);F.note(yy[1]-yy[0])
 for y in yy:audit(G,y)
 return F.counts,F.lift(F.wit)
def residual(AA,BB,FF,direct):
 tally=Counter();ds=0
 for i,h in enumerate(FF):
  d=h.degree();cs,w=fiber(h,AA,BB,direct);keep('fiber%02d'%i,p,h,w);ds+=d
  for t,n in cs.items():tally[t]+=d*n
  print('field',i,'degree',d,'counts',sorted(cs.items()),flush=True)
 assert (tally['simple fourth'],tally['double fourth'])==(1341,87)
 assert len(FF)==65 and ds==1428 and tally['cardinal survives']==tally['full degree-sixth rejection']==443
 assert tally['infinite shape eliminated by row rank']+tally['infinite shape eliminated by cardinal rank']==2856
 print('65 complete fields; 1428 fourths; 2856 distinct prospective fifths, total cases',sorted(tally.items()),flush=True)
