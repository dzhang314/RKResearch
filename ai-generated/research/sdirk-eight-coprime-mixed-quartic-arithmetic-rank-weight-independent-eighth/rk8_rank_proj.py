from rk8_rank_shape import *
import sys
from rk8_rank_syl import syl
def norm(q):return red(q*sub(q,4,-v0))
@lru_cache(None)
def base():
 Q,F,G,h,hs,J,D,A,B,C,L,TC,TL=geometry0();ds=[syl(a,b,red,coef,1) for a,b in ((Q,F),(Q,G),(F,G))];ns=[norm(q) for q in ds];print('rank-loss necessary projected bidegrees (s,t)',[a.degrees()[2:4] for a in ds],flush=True)
 z=ns[0]
 for q in ns[1:]:z=z.gcd(q)
 print('rational norm common base curves',[(g.degrees()[2:4],k,str(g)[:90]) for g,k in z.factor()[1]],flush=True);return ds,ns,z
if __name__=='__main__':base()
