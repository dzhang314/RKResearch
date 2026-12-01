from geometry import *
from odd_edges import edges
from odd_fibres import *
def run():
 z=orig();m,R0=project(z)
 for M in m:edges(M,R0)
 out=[]
 with tempfile.TemporaryDirectory()as w:
  lib=CDLL(str(so.norm.compile_(Path(w),'fnorm')))
  for p in(65537,786433):
   fields,mm,ws=setup(z,m,R0,p);ds=[];rows=[]
   for M in mm:
    rs,d=outer(M,ws,p,lib);ds.append([dg(r)for r in rs])
    if d.degree():rows=method(p,fields,M,ws,d,gate)
   out.append(dict(p=p,raw=ds,d=enc(d),s=rows[0],pi=rows[1],unit=rows[2]))
 return out
if __name__=='__main__':
 s=json.dumps(run(),separators=(',',':'))+'\n';f=D/'controls.json'
 if '--emit'in sys.argv:f.write_text(s)
 else:assert f.read_text()==s
