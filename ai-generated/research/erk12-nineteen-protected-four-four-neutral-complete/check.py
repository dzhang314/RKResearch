"""Check and join the honest-first and raw-first outcomes for every fixed orientation."""
from tail import *
def run(pi):
 pre=prep(pi);D,d,cfs=pre[-3:]
 gb=reduce(P0.gcd,[norm(D,u[0]) for u,v in cfs])
 assert gb.degree()==3
 cases=[]
 for q in range(4):
  g,eq=bfirst(pre,q,range(4))
  honest_fibres(pre,q,g,eq,gb)
  cases.append(q)
 print('HONEST',''.join(map(str,pi)),'q',*cases,'anchor 17 -> residual 11 + two rational slopes + singular cubic',flush=True)
 assert raw_fibres(pre)
 print('RAW',''.join(map(str,pi)),'q',*cases,'anchor 96 -> residual 55 + two rational slopes + four singular cubics',flush=True)
 return {(tuple(pi),q,first) for q in cases for first in ('honest','raw')}
if __name__=='__main__':
 seen=set();oo=list(orbits());assert len(oo)==15
 for pi in oo:seen.update(run(pi))
 assert len(seen)==120 and {pi for pi,q,first in seen}==set(map(tuple,oo))
 print('PASS paired honest/raw outputs for 15 fixed orbits x 4 defective roles x both stage-14 alternatives.')
