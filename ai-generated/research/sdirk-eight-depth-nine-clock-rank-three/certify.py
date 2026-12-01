from sources import *
from fibres import begin,fieldgate
from fourth import test
from edges import edges
from ctypes import CDLL
import tempfile
def run():
 E=S.inputs();M,W=cover(E);edges(M,W);out=[]
 with tempfile.TemporaryDirectory()as w:
  lib=CDLL(str(norm.compile_(Path(w),'fnorm')))
  for p in (65537,786433):
   y,m,rs,d,raw=begin(E,M,W,p,lib);r=fieldgate(p,y,m,rs,d,test);r['outer']=[sha256(repr(list(map(int,z))).encode()).hexdigest()for z in raw];out.append(r)
 return out
if __name__=='__main__':
 s=json.dumps(run(),separators=(',',':'))+'\n';f=D/'controls.json'
 if '--emit'in sys.argv:f.write_text(s)
 else:assert f.read_text()==s
