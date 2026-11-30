"""Reach exact structured literal for the single-B6 rank-one residue continuation."""
from shift10 import *
import json,gzip,hashlib,argparse
def encode(w):
    B,ex,L,P0=w
    A,c,p,b,az,pZ,bZ,t,EA,EAz,bt,S,SZ,V,J,Q0,N,F0,h,eps,L0=B
    f=lambda a:str(Q(a))
    g=lambda z:[str(F(z).a[j])for j in range(3)]
    r=lambda u:[f(v)for v in u]
    raw=P(X*(X-E))*N
    l0=L0.monic()
    u=[l0.eval(0)/raw.diff().eval(0)]+[Q(0)]*6+[l0.eval(E)/raw.diff().eval(E)]+[
       l0.eval(c)/raw.diff().eval(c)for c in c[8:]]
    uZ=pe(l0,t)/pe(raw.diff(),t)
    out=dict(A=[r(x)for x in A],c=r(c),p=r(p),b=r(b),AZ=[g(z)for z in az],pZ=g(pZ),bZ=g(bZ),
        EA=r(EA),EAZ=g(EAz),bt=f(bt),S=r(S),SZ=g(SZ),ex=[g(z)for z in ex],V=r(co(V)),
        s7=r(u),s7z=g(uZ),F0=r(co(F0)),h=r(co(h)))
    return (json.dumps(out,separators=(',',':'),sort_keys=True)+'\n').encode()

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--emit',type=Path)
    a=p.parse_args();q=encode(cont())
    print('Literal SHA-256',hashlib.sha256(q).hexdigest(),len(q),flush=True)
    if a.emit:a.emit.write_bytes(gzip.compress(q,mtime=0))
    else:assert gzip.decompress(Path(__file__).with_name('literal.json.gz').read_bytes())==q
