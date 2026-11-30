"""Exact coefficient literal for the changed rough-grade-six entrance."""
from release import *
import argparse,gzip,hashlib,json
def enc(q):
    A,c,N0,N1,d,B,m,w,lam,taps=q
    f=lambda z:[str(F(z).a[i])for i in range(12)]
    ff=lambda a:[f(v)for v in a]
    out=dict(A=[ff(r)for r in A],c=ff(c),nu=ff(N0),nu1=ff(N1),d=ff(d),B=ff(B),
        m=list(map(str,co(m))),w=w,lam=f(lam),taps=[ff(u)for u in taps])
    return (json.dumps(out,separators=(',',':'),sort_keys=True)+'\n').encode()
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--emit',type=Path)
    a=p.parse_args();w=enc(exact())
    print('Literal SHA-256',hashlib.sha256(w).hexdigest(),len(w),flush=True)
    if a.emit:a.emit.write_bytes(gzip.compress(w,mtime=0))
    else:assert w==gzip.decompress(Path(__file__).with_name('literal.json.gz').read_bytes())
