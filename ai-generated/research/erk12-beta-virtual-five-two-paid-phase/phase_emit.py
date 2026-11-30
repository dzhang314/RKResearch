"""Portable exact source packet for cubic times quintic literal replay."""
from phase import *
import gzip,hashlib,json,argparse

def encode(v):
    A,p,b,c,Az,pz,bz,t,AE,AEz=v
    f=lambda a:[str(F(a).a[k])for k in range(3)]
    g=lambda a:[f(z)for z in L(a).a]
    D=dict(cubic=CP,V=[f(x)for x in L.V],
           A=[[f(x)for x in row]for row in A],p=[f(x)for x in p],b=[f(x)for x in b],
           c=[f(x)for x in c],az=[g(x)for x in Az],pz=g(pz),bz=g(bz),
           endpoint=[f(x)for x in AE],endpoint_z=g(AEz),b20=str(B20))
    return (json.dumps(D,separators=(',',':'),sort_keys=True)+'\n').encode()
if __name__=='__main__':
    pa=argparse.ArgumentParser()
    pa.add_argument('--emit',type=Path,default=None)
    opt=pa.parse_args()
    payload=encode(exact())
    print('Canonical raw literal SHA-256',hashlib.sha256(payload).hexdigest(),'bytes',len(payload),flush=True)
    if opt.emit is None:
        assert payload==gzip.decompress(Path(__file__).with_name('literal.json.gz').read_bytes())
        print('Literal byte match.')
    else:opt.emit.write_bytes(gzip.compress(payload,mtime=0))
