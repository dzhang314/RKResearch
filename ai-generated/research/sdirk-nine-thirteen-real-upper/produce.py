from construct import form
from base import P,D8,C3
from tower import F,q,z,encode
from pathlib import Path
import json,gzip,sys
d=Path(__file__).resolve().parent
def archive():
 assert len(P(D8).factor()[1])==len(P(C3).factor()[1])==1
 bs,N,b,k=form(F,q,z);print('original degree-24 tableau, all five monic pairs nondegenerate and all eight diagonal blocks of N zero',flush=True)
 size=max(len(repr(a))for row in N for a in row);print('largest coefficient string',size,flush=True)
 data={'field':[D8,C3],'clock_blocks':[[encode(bl.h)]if bl.dim==1 else [encode(bl.p),encode(bl.s)]for bl in bs],'N':[[encode(x)for x in row]for row in N],'b':[[encode(x)for x in row]for row in b],'kappa':encode(k)}
 raw=(json.dumps(data,separators=(',',':'),sort_keys=True)+'\n').encode();path=d/'tableau.json.gz'
 if '--emit'in sys.argv:path.write_bytes(gzip.compress(raw,mtime=0))
 else:assert gzip.decompress(path.read_bytes())==raw
 from hashlib import sha256
 print('uncompressed canonical rooted tableau',len(raw),'bytes SHA256',sha256(raw).hexdigest(),flush=True)
 return bs,N,b
if __name__=='__main__':archive()
