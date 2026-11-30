from sym import *
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'sdirk-eight-silent-eighth-single-hole-diagonal-finite'))
from diagonals import assignment
@lru_cache(None)
def exact():
 (F,G,Z,H),d2,D,W=orig();caps=lambda z:[max((n[1] for n in z.to_dict() if n[2]==j),default=-100000) for j in range(z.degrees()[2]+1)];out=[]
 for z in (Z,H):
  A=rd(G.resultant(z,3));print('original exact inner mixed-height bounds',A.degrees(),len(A.to_dict()),'outer tropical',assignment(caps(A),caps(F)),flush=True);out.append(A)
 return F,G,Z,H,*out
if __name__=='__main__':exact()
