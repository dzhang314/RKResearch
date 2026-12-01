from sources import *
from fields import diagonal,ratios,reconstruct
from faces import prove
import json,sys
def run():
 E,S,M=prep();W,info=generate(E,S);sixth(E,S,M,W);prove(M,W[0]);J=[]
 for p in(1009,1013):
  assert all(int(x['content'])%p for x in info)
  d=diagonal(p,M,W);parts=ratios(p,E,S,M,W,d);J.append(reconstruct(p,d,parts))
 return {'inner':info,'fields':J}
if __name__=='__main__':
 v=json.dumps(run(),separators=(',',':'))+'\n';f=D/'controls.json'
 if '--emit'in sys.argv:f.write_text(v)
 else:assert f.read_text()==v
