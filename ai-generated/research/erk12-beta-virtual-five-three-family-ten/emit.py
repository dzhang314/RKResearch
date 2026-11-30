"""Exact quadratic literal emitter with deterministic rational coefficient encoding."""
from literal10 import *
from algebraic import numberfield,F
from pathlib import Path
import gzip,hashlib,json,argparse

def serialize(d,k,P,A,p,c,R,T,defect):
 ff=lambda u:[str(F(u).a[j])for j in range(2)]
 dat={'poly':[str(v)for v in P.all_coeffs()[::-1]],
      'k':ff(k),'A':[[ff(z)for z in row]for row in A],'p':[ff(z)for z in p],'c':[ff(z)for z in c],
      'R':[ff(z)for z in R],'theta':[ff(z)for z in T],'defect':ff(defect)}
 return (json.dumps(dat,separators=(',',':'),sort_keys=True)+'\n').encode()

if __name__=='__main__':
 p0=argparse.ArgumentParser()
 p0.add_argument('--emit',type=Path,default=None)
 args=p0.parse_args()
 d,k,P=numberfield()
 A,p,c,R,Theta,defect=build(d,k,F)
 assert defect
 a=serialize(d,k,P,A,p,c,R,Theta,defect)
 print('Exact literal raw SHA-256:',hashlib.sha256(a).hexdigest(),'; bytes',len(a),flush=True)
 print('Quadratic P:',[str(t)for t in P.all_coeffs()[::-1]],flush=True)
 print('Parameter k as field coordinates:',[str(k.a[j])for j in range(2)],flush=True)
 if args.emit is None:
  assert a==gzip.decompress(Path(__file__).with_name('literal.json.gz').read_bytes())
  print('Canonical compressed literal matches exactly.')
 else:args.emit.write_bytes(gzip.compress(a,mtime=0))
