"""Rebuild or compare the exact late same-clock echo literal."""
from echo import *
import argparse,gzip,hashlib,json
def encode(w):
    B,A,ex,L,Lz,ea,eaz,spl,f,d,_=w
    R=lambda a:[str(x)for x in a]
    E=lambda x:[str(F(x).a[i])for i in range(4)]
    data=dict(A=[R(a)for a in A],V=R(co(B.V)),b=R(B.b),p=R(B.p),c=R(B.c),
        AZ=[E(t)for t in B.AZ],bZ=E(B.bZ),pZ=E(B.pZ),bt=str(B.bt),
        nu=R(B.nu),nuz=E(B.nuz),ex=[E(z)for z in ex],
        late=R(L),latez=E(Lz),ea=R(ea),eaz=E(eaz[1]),eal=str(eaz[0]),
        split=str(spl),factor=str(f))
    return (json.dumps(data,sort_keys=True,separators=(',',':'))+'\n').encode()
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--emit',type=Path)
    p=ap.parse_args()
    t=encode(cont())
    print('Literal raw SHA-256',hashlib.sha256(t).hexdigest(),len(t),flush=True)
    if p.emit:p.emit.write_bytes(gzip.compress(t,mtime=0))
    else:assert t==gzip.decompress(Path(__file__).with_name('literal.json.gz').read_bytes())
