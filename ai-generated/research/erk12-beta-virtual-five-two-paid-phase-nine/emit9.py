"""Write or byte-match the exact 20-row signed continuation."""
from shift9phase import *
import argparse,gzip,hashlib,json
def encode(Z):
    B,Aq,S,Sq,L,P,Q0=Z
    A,p,b,c,Az,pz,bz,X,EA,EAz=B
    f=lambda a:[str(F(a).a[k])for k in range(3)]
    g=lambda a:[f(z)for z in W(a).a]
    D=dict(cubic=CP,V=[f(x)for x in W.V],A=[[f(x)for x in a]for a in A],p=[f(x)for x in p],
           b=[f(x)for x in b],c=[f(x)for x in c],az=[g(x)for x in Az],pz=g(pz),bz=g(bz),
           extra=[g(x)for x in Aq],endpoint=[f(x)for x in EA],endpoint_z=g(EAz),b20=str(B20),
           S=[f(x)for x in S],Sz=g(Sq),L=[f(x)for x in L],P=[f(x)for x in P],Q=[f(x)for x in Q0])
    return (json.dumps(D,separators=(',',':'),sort_keys=True)+'\n').encode()
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--emit',type=Path)
    u=a.parse_args()
    data=encode(cont())
    print('Canonical decompressed SHA-256',hashlib.sha256(data).hexdigest(),len(data),flush=True)
    if u.emit:u.emit.write_bytes(gzip.compress(data,mtime=0))
    else:
        assert gzip.decompress(Path(__file__).with_name('literal.json.gz').read_bytes())==data
        print('Exact literal byte match.')
