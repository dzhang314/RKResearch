"""Canonical cubic literal for the exact paid-H, nonterminal shifted fixture."""
from shifted9 import *
from pathlib import Path
import argparse,gzip,hashlib,json

def encode(y,A,p,c,h,theta,S,poly,defect):
    q=lambda z:[str(F(z).a[j])for j in range(3)]
    d={'P':CP,'A':[[q(x)for x in row]for row in A],'p':[q(x)for x in p],
       'c':[q(x)for x in c],'h':[q(x)for x in h],'theta':[q(x)for x in theta],
       'carrier':[q(x)for x in S],'carrier_poly':[q(x)for x in poly],
       'defect':q(defect)}
    return (json.dumps(d,separators=(',',':'),sort_keys=True)+'\n').encode()

if __name__=='__main__':
    import sys
    pp=argparse.ArgumentParser()
    pp.add_argument('--emit',type=Path,default=None)
    ns=pp.parse_args()
    y=field();A,p,c,h,theta,S,_,_,poly,defect=shifted9(y,F)
    data=encode(y,A,p,c,h,theta,S,poly,defect)
    assert defect and poly[-1]
    print('Raw literal SHA-256',hashlib.sha256(data).hexdigest(),'bytes',len(data))
    if ns.emit is None:
        path=Path(__file__).with_name('literal.json.gz')
        assert data==gzip.decompress(path.read_bytes())
        print('Exact canonical literal byte match.')
    else:ns.emit.write_bytes(gzip.compress(data,mtime=0))
